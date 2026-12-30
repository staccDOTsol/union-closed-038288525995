"""Run from the checkout root with python3 -I -B ci/verify.py."""
from hashlib import sha256
from importlib import metadata
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
PIN = "leanprover/lean4:v4.37.1"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PROOFS = ("UnionClosedCore.lean", "HGRInvariance.lean", "EntropyEndpoint.lean")
AUDIT = "audit_v2.py"
ORIGINAL = "certify_improved_bound.py"
V2 = "certify_two_step.py"
V3 = "certify_resampling_v3.py"
PROGRAMS = (AUDIT, ORIGINAL, V2, V3)
SUMS = "SHA256SUMS.txt"
CONTRACT = "ci/contract.json"
WORKFLOW = ".github/workflows/lean-and-companion-ci.yml"


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


def unique(pairs):
    obj = {}
    for name, value in pairs:
        require(name not in obj, f"duplicate entry {name}")
        obj[name] = value
    return obj


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique)


def inventory(directory=Path(".")):
    for path in directory.iterdir():
        if path == Path(".git"):
            continue
        require(not path.is_symlink(), f"symlink {path}")
        if path.is_dir():
            yield from inventory(path)
        else:
            require(path.is_file(), f"non-regular file {path}")
            yield str(path)


def integrity():
    files = set(inventory())
    required = {SUMS, "ci/verify.py", CONTRACT, WORKFLOW, "lean-toolchain",
                "P0_FIX_RESULT.md", "NEXT_STEP_RESULT_V3.md.sha256"}
    require(required <= files, f"missing files {sorted(required - files)}")
    require({f for f in files if f.endswith(".lean")} == set(PROOFS), "Lean inventory changed")
    programs = {f for f in files if f.endswith((".py", ".cpp", ".cc", ".cxx"))}
    require(programs == set(PROGRAMS) | {"ci/verify.py"}, "companion inventory changed")
    raw = Path(SUMS).read_bytes()
    listed = set()
    for line in raw.splitlines(keepends=True):
        match = re.fullmatch(rb"[0-9a-f]{64}  ([A-Za-z0-9_./-]+)\n", line)
        require(match, f"malformed checksum line {line!r}")
        name = match[1].decode("ascii")
        require(name in files and name != SUMS and name not in listed,
                f"invalid or duplicate manifest entry {name}")
        listed.add(name)
    missing = files - listed - {SUMS}
    require(not missing, f"unlisted files {sorted(missing)}")
    check = ["sha256sum"] if shutil.which("sha256sum") else ["shasum", "-a", "256"]
    subprocess.run([*check, "--strict", "--check", SUMS, "NEXT_STEP_RESULT_V3.md.sha256"],
                   check=True, stdout=subprocess.DEVNULL)
    print(f"Strict SHA-256 verified for all {len(listed)} files and the detached V3 checksum", flush=True)
    return raw


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=600)
    if result.returncode or result.stderr:
        sys.stderr.buffer.write(result.stdout[-2000:] + result.stderr[-2000:])
        raise SystemExit(f"{command[-1]} exited {result.returncode} or wrote to stderr")
    return result.stdout


def interval_python(temp):
    """Prefer the isolated interpreter's installation. Never modify its packages."""
    try:
        if metadata.version("mpmath") == "1.3.0":
            return []
    except metadata.PackageNotFoundError:
        pass
    # The pure-Python wheel is importable directly. Verify it before giving it
    # to the isolated child, even on a runner without pip.
    wheel = temp / "mpmath-1.3.0-py3-none-any.whl"
    url = ("https://files.pythonhosted.org/packages/43/e3/"
           "7d92a15f894aa0c9c4b49b8ee9ac9850d6e63b03c9c32c0367a13ae62209/" + wheel.name)
    print("Fetching pinned mpmath 1.3.0 for this replay", flush=True)
    with urlopen(url, timeout=30) as response:
        data = response.read(600000)
    require(sha256(data).hexdigest() == "a0b2b9fe80bbcd81a6647ff13108738cfb482d481d826cc0e02f5b35e5c88d2c",
            "mpmath wheel digest mismatch")
    wheel.write_bytes(data)
    return ["-c", "import runpy, sys; sys.path.insert(0, sys.argv[1]); "
            "del sys.argv[:2]; runpy.run_path(sys.argv[0], run_name='__main__')", str(wheel)]


def replay(name, spec, temp, env):
    require(spec.keys() == {"stdout_sha256", "lines", "summary", "counts"}, f"{name} contract")
    print(f"Running {name}", flush=True)
    setup = interval_python(temp) if name == ORIGINAL else []
    output = run([sys.executable, "-I", "-B", *setup, name], ROOT, env)
    lines = output.decode("utf-8").splitlines()
    digest = sha256(output).hexdigest()
    require(lines and len(lines) == spec["lines"] and lines[-1] == spec["summary"],
            f"{name} unexpected transcript length or result {lines[-1:]}")
    for row in spec["counts"]:
        require(lines.count(row) == 1, f"{name} coverage mismatch for {row}")
    require(digest == spec["stdout_sha256"], f"{name} unexpected stdout SHA-256 {digest}")
    print(lines[-1], flush=True)
    return lines


# Read only declarations owned by each newly compiled module. In particular
# this includes private theorems and compiler-generated proofs absent from
# the independent source-level audit. Keep the audited abbreviation separate.
PROBE = r"""import Lean
import UnionClosedCore
import HGRInvariance
import EntropyEndpoint
open Lean
run_cmd do
  let env ← getEnv
  for mod in [`UnionClosedCore, `HGRInvariance, `EntropyEndpoint] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let mut rows : Array Json := #[]
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let ci ← getConstInfo name
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      if ci.isAxiom then throwError "custom axiom {name}"
      if ci.isTheorem || name == `HGRInvariance.ratRing then
        let axs ← collectAxioms name
        rows := rows.push (Json.arr #[toJson name.toString, toJson ci.isTheorem,
          toJson (axs.map fun a => a.toString), toJson (toString ci.type)])
    IO.FS.writeFile (mod.toString ++ ".json") (Json.arr rows).compress

example : HGRInvariance.ell₂ =
    (EntropyEndpoint.ellN : Rat) / (EntropyEndpoint.ellD : Rat) := by decide +kernel

open V3.Corner in
example : neg high * TwoStep.unit + slope * V3.shift < pos low * TwoStep.unit ∧
    pos high * TwoStep.unit < neg low * TwoStep.unit + slope * (V3.shift+1) := V3.Corner.tight
"""


def original_parameters(lines):
    # The original Lean theorem uses local let bindings, not exported constants.
    def fraction(label):
        matches = re.findall(r"^" + label + r"\s*= ([0-9]+)/([0-9]+)", "\n".join(lines), re.M)
        require(len(matches) == 1, f"missing or repeated parameter {label}")
        return tuple(map(int, matches[0]))

    e, d = fraction("ELL1")
    t, u = fraction("TAU1")
    m, n = fraction("M1")
    c, k = fraction("C1=1-M1")
    require(n == k > 0 and d > 0 and u > 0, "original parameter denominators")
    return f"""
example : 0 < {e} ∧ {e} < {d} ∧ {e} * {e} = {t} ∧ {d} * {d} = {u} ∧
    {n} < 2 * {m} ∧ {m} < {n} ∧ {c} + {m} = {n} := UnionClosedCore.c1_parameters_valid
example : {e} * {e} * 10000000 < 4 * {d} * {d} * 1241437 :=
    HGRInvariance.ell1_hgr_bound_exact
"""


def parameter_checks(transcripts):
    # Bind both passing targets and their shifts to Lean's definitions.
    values = {}
    for script, target, shift in [(V2, "TwoStep.cNum", "TwoStep.shift"), (V3, "V3.target", "V3.shift")]:
        match = re.search(r" at c = ([0-9]+)/([0-9]+)$", transcripts[script][-1])
        require(match, f"missing target in {script}")
        c, unit = map(int, match.groups())
        require(unit == 10**18 and c > 2*unit//5, "invalid target scale or shift")
        values.update({"TwoStep.unit": unit, target: c, shift: c - 2*unit//5})

    # Recover the oriented limiting corner from the table used in the replay.
    bands = read_json("resampling_v3.json")
    band = bands[16]
    require((bands[15]["end"], band["end"]) == (535000, 560000), "wrong witness band")
    i, j = 23, 24
    n = len(band["nodes"]) - 1
    record = band["indices"][i*n - i*(i-1)//2 + j-i]
    require(record == 63, "wrong witness record")
    s, a, _, g, *_ = band["records"][record]
    corner = dict(M=10**16, x=band["nodes"][j], y=band["nodes"][i],
                  s=s, a=a, gp=max(g, 0), gn=max(-g, 0))
    for axis, index in [("x", j), ("y", i)]:
        for letter, value in zip("klr", band["columns"][index]):
            corner[letter + axis] = value
    values.update({"V3.Corner." + key: val for key, val in corner.items()})
    require(all(type(v) is int and v >= 0 for v in values.values()), "invalid Lean parameters")
    bindings = "".join(f"example : {name} = {v} := by decide +kernel\n" for name, v in values.items())
    return bindings + original_parameters(transcripts[ORIGINAL])


def compile_proofs(contract, transcripts, temp, env):
    lean = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    env = dict(env, LEAN_PATH=str(temp), ELAN_TOOLCHAIN=PIN)
    for filename in PROOFS:
        shutil.copyfile(filename, temp / filename)
        run([*lean, "-o", Path(filename).stem + ".olean", filename], temp, env)
    (temp / "Audit.lean").write_text(PROBE + parameter_checks(transcripts), encoding="utf-8")
    run([*lean, "Audit.lean"], temp, env)

    for filename in PROOFS:
        expected = contract["proofs"][filename]
        require(expected, f"empty theorem inventory for {filename}")
        rows = read_json(temp / (Path(filename).stem + ".json"))
        observed = unique((name, sorted(axs)) for name, theorem, axs, _ in rows if theorem)
        definitions = unique((name, sorted(axs)) for name, theorem, axs, _ in rows if not theorem)
        wanted = contract["definitions"] if filename == "HGRInvariance.lean" else {}
        require(definitions == wanted, f"{filename} definition dependencies changed")
        for name in sorted(expected.keys() | observed.keys()):
            actual, locked = observed.get(name), expected.get(name)
            require(actual is not None and actual == locked and set(actual) <= STANDARD,
                    f"{filename} {name} expected {locked}, observed {actual}")
        types = sorted((name, typ) for name, _, _, typ in rows)
        digest = sha256(json.dumps(types, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
        require(digest == contract["types_sha256"][filename], f"{filename} theorem type drift {digest}")
        empty = sum(not axs for axs in observed.values())
        print(f"{filename} matched {len(observed)} compiled theorems, {empty} axiom-free", flush=True)


def main():
    require(len(sys.argv) == 1 and sys.flags.isolated and sys.dont_write_bytecode and __debug__,
            "usage: python3 -I -B ci/verify.py")
    require(Path.cwd() == ROOT, "run from the checkout root")
    before = integrity()
    try:
        require(Path("lean-toolchain").read_bytes() == (PIN + "\n").encode(), "wrong Lean pin")
        contract = read_json(CONTRACT)
        require(contract.keys() == {"proofs", "definitions", "types_sha256", "companions"},
                "unexpected contract keys")
        require(contract["proofs"].keys() == contract["types_sha256"].keys() == set(PROOFS),
                "contract must cover all three Lean modules")
        require(contract["definitions"] == {"HGRInvariance.ratRing": sorted(STANDARD)}, "ratRing contract")
        require(contract["companions"].keys() == set(PROGRAMS), "incomplete companion contract")
        with tempfile.TemporaryDirectory(prefix="union-closed-") as scratch:
            temp = Path(scratch)
            env = dict(os.environ, TMPDIR=scratch, TMP=scratch, TEMP=scratch)
            transcripts = {p: replay(p, contract["companions"][p], temp, env) for p in PROGRAMS}
            compile_proofs(contract, transcripts, temp, env)
            size = sum(f.stat().st_size for f in temp.rglob("*") if f.is_file())
            require(size < 30_000_000, f"oversized build {size} bytes")
            print(f"Temporary build before cleanup: {size:,} bytes", flush=True)
    finally:
        require(integrity() == before, "manifest changed during verification")


if __name__ == "__main__":
    main()
