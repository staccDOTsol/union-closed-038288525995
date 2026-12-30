"""Compile all three standalone proofs and audit each theorem, including private helpers."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RATIONAL = {"HGRInvariance." + name for name in (
    "rat_unscale", "rat_pi5_sequential_hgr", "ell₂_in_unit", "ell₂_factor",
    "ell₂_sequential_hgr", "ell₂_fair_sharp", "ell₂_optimal")}
RING = "HGRInvariance.ratRing"


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def run(args, source=None):
    p = subprocess.run(LEAN + args, cwd=ROOT, input=source, text=True,
                       env=dict(os.environ, LEAN_PATH="", ELAN_TOOLCHAIN="leanprover/lean4:v4.37.1"),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(p.returncode == 0, p.stdout)
    return p.stdout


def declarations(src):
    # These files use non-nested block comments and named namespaces.
    code = re.sub(r"/-.*?-/|--[^\n]*", " ", src, flags=re.S)
    check(not re.search(r'"|/-|-/|\b(import|axiom|sorry|admit|native_decide|sorryAx|unsafe|extern|implemented_by|run_cmd)\b',
                        code), "forbidden token or unsupported source syntax")
    code = re.sub(r"^set_option (?:maxRecDepth|maxHeartbeats) [1-9][0-9]*(?: in)?$", "", code, flags=re.M)
    check(not re.search(r"\bset_option\b", code), "unapproved option override")
    names, stack = [], []
    for line in code.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            check(stack.pop() == line.split()[1], line)
        match = re.fullmatch(r"(?:private )?theorem (\w+).*", line)
        if match:
            names.append(".".join(stack + [match[1]]))
    check(not stack and len(names) == len(set(names)) == len(re.findall(r"\btheorem\b", code)), "declaration scan")
    return names


def audit():
    version = run(["--version"]).strip()
    check(version.startswith("Lean (version 4.37.1,"), version)
    # Keep the same audit transcript on every platform.
    print(version.split(",")[0] + ")", flush=True)
    sources = []
    results = {}
    for filename in ("UnionClosedCore.lean", "HGRInvariance.lean", "EntropyEndpoint.lean"):
        src = (ROOT / filename).read_text(encoding="utf-8")
        names = declarations(src)
        run([filename])
        # Replace printed queries in memory so every declaration is printed exactly once.
        src = re.sub(r"^#print axioms .*?$", "", src, flags=re.M)
        sources.append(src)
        queries = names + ([RING] if filename == "HGRInvariance.lean" else [])
        report = run(["--stdin"], src + "\n" + "".join(f"#print axioms {n}\n" for n in queries))
        lines = report.splitlines()
        check(len(lines) == len(queries), report)
        for name, line in zip(queries, lines):
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
            check(match and (match[1] == name or match[1].endswith("." + name)), line)
            axioms = set(match[2].split(", ")) if match[2] else set()
            check(axioms == (ALLOWED if name in RATIONAL or name == RING else set()), line)
            if name != RING:
                results[name] = axioms
            print(line)
        print(f"{filename}   {sum(not results[n] for n in names)}/{len(names)} empty", flush=True)
    # Kernel-check the shared rational parameter without making either file import the other.
    run(["--stdin"], "\n".join(sources[1:]) + """
example : HGRInvariance.ell₂ =
    (EntropyEndpoint.ellN : Rat) / (EntropyEndpoint.ellD : Rat) := by decide +kernel
""")
    check(RATIONAL <= results.keys(), "missing rational specialization")
    print(f"PASS   {len(results)} theorems, {sum(not a for a in results.values())} empty, "
          "all within std-3. Shared ell verified.")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B audit_v2.py")
    audit()
