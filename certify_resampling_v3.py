"""Integer replay of the V3 corner/plane certificates. Python 3.9+, no optimizer.

See NEXT_STEP_RESULT_V3.md for the entropy argument and attribution of the
adapted tables. All three processes use the same exact acceptance predicates.
"""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

# Load only this sibling in isolated mode, including in spawned workers.
spec = spec_from_file_location("certify_two_step", Path(__file__).with_name("certify_two_step.py"))
v2 = module_from_spec(spec)
spec.loader.exec_module(v2)
B, LOG2, M, UNIT = v2.B, v2.LOG2, v2.M, v2.UNIT
check_band, log_bounds, require = v2.check_band, v2.log_bounds, v2.require

DIGEST = "bec9404698f36d3be274856216557b75c151c82299a0270214168a5b04e0d044"
SHIFT = 1110805350696172
TARGET = 2*UNIT//5 + SHIFT
MICRO = M*B//10**6


def check_one(job):
    band, left = job
    right = band["end"] * MICRO
    # V2's check_band checks all zero slopes strictly and returns the
    # minimum of 1 and all positive-slope lower ratios, before rounding.
    (gap, slope), corners, pairs = check_band(band, left, right)
    require(slope > 0 and gap*UNIT > SHIFT*slope, f"threshold at {band['end']}")
    return band["end"], corners, pairs, gap*UNIT//slope


def next_unit_fails(band, left):
    """A strict upper bound at a specified corner excludes one larger lattice unit."""
    i, j, b, d = (23, 24, 23, 24)
    n = len(band["nodes"])-1
    idx = band["indices"][i*n-i*(i-1)//2+j-i]
    require(b in (i,i+1) and d in (j,j+1) and i <= j, "witness rectangle")
    require(idx == 63 and left == 535000*MICRO and band["end"] == 560000, "witness record")
    s, a, _, g, *_ = band["records"][idx]
    x, y = band["nodes"][d], band["nodes"][b]
    kx, lx, rx = band["columns"][d]
    ky, ly, ry = band["columns"][b]
    require(kx+ky > 0 and 2*max(lx, ly) <= 5*M, "witness columns")

    def h_upper(z):
        return -sum(v*log_bounds(v, M)[0] for v in (z, M-z) if v)

    u, v, w = (log_bounds(p, M*M)[1] for p in (s*a, s*(M-a), M*(M-s)))
    gap = (5*M//2-ly+ry)*h_upper(x) + (5*M//2-lx+rx)*h_upper(y)
    gap += 6*(x*(M-y)*u + y*(M-x)*v + (M-x)*(M-y)*w) + (M*M-x*y)*g*(B//M)
    gap += left*(lx+ly)-band["end"]*MICRO*(rx+ry)
    gap -= B*((x-3*M//5)*ky+(y-3*M//5)*kx)
    slope = M*B*(kx+ky)
    require(gap*UNIT < (SHIFT+1)*slope, "next unit not excluded")
    print(f"Upper gap numerator {gap}, slope {slope}. Next unit fails at cell {(i,j)}, nodes {(b,d)}.")


def main():
    raw = Path(__file__).with_name("resampling_v3.json").read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "data digest")
    require(2*B*9 < 8*65*3**65 and LOG2+33 < B*7//10, "log estimates")
    require(B % M == M % 10**6 == 0 and 0 < SHIFT < UNIT, "scales")
    bands = json.loads(raw)
    left, jobs = M*B//5000, []
    for band in bands:
        end = band["end"]
        require(type(end) is int and left < end*MICRO, "entropy interval")
        jobs.append((band, left))
        left = end*MICRO
    require(len(jobs) == 19 and left == 7*M*B//10, "coverage")
    next_unit_fails(*jobs[16])
    # Start the largest tables first. Only the proposals in pair_test use floats.
    jobs.sort(key=lambda item: -len(item[0]["records"]))
    with ProcessPoolExecutor(max_workers=3) as pool:
        rows = sorted(pool.map(check_one, jobs))
    require([row[0] for row in rows] == [band["end"] for band in bands], "band coverage")
    for end, corners, planes, shift in rows:
        print(f"{end:6d} {corners:6d} {planes:6d} {shift}")
    total = sum(z[1] for z in rows), sum(z[2] for z in rows)
    require(total == (134412, 179102) and min(z[3] for z in rows) == SHIFT, "counts and minimum")
    print(f"PASS {total[0]} corners and {total[1]} planes at c = {TARGET}/{UNIT}")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B certify_resampling_v3.py")
    main()
