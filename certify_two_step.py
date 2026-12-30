"""Check the shifted corner and supporting plane inequalities of Yang & Zhang, Hexagon 2612.01413v1.

Uses their unmodified integer data (CC BY 4.0, see NEXT_STEP_RESULT_V2.md).
Trial points are proposed numerically. Every acceptance test uses integers.
No downloaded programs are executed.
"""
import hashlib
import json
from itertools import combinations_with_replacement, product
from pathlib import Path
from math import prod
import sys

M = 10**16
B = 10**30
SHIFT = 994930761064  # units of 10^-18
UNIT = 10**18
DIGEST = "dc3b8fd5578d5348d27acc2fb1c7de2642c016f8bdfdafd09a1e23f04d3716eb"


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def series(n, d):
    """Lower bound on B log(n/d) for d <= n <= 2d."""
    require(0 < d <= n <= 2*d, "atanh range")
    a, b = n-d, n+d
    return sum(2*B*a**k // (k*b**k) for k in range(1, 64, 2))


LOG2 = series(2, 1)


def log_bounds(n, d):
    """Outward-rounded bounds for B log(n/d)."""
    require(0 < n <= d, "log range")
    k = 0
    while n < d:
        n *= 2
        k += 1
    t = series(n, d) - k*LOG2
    return t - 33*k, t + 33


def entropy(x):
    """Lower bound on MB h(x/M), shared between both sides of the test."""
    return -sum(n*log_bounds(n, M)[1] for n in (x, M-x) if n)


def proposal(weights):
    """Find trial ratios r_i by iteration on xi_i/xi_5. No proof relies on convergence."""
    base = [v/weights[4] for v in weights[:4]]
    w = base
    for _ in range(35):
        a, b, c, d = w
        p, q, r = a*b+c*d+(a+b)*(c+d), a*b*(c+d)+c*d*(a+b), a*b*c*d
        # z = T/xi_5 solves z^3 = p z^2 + q z + r.
        z = p + q**0.5 + r**(1/3)
        for _ in range(12):
            update = (((z-p)*z-q)*z-r) / ((3*z-2*p)*z-q)
            z -= update
            if abs(update) < 1e-14*z:
                break
        other = (1+b+c+d, 1+a+c+d, 1+a+b+d, 1+a+b+c)
        nxt = [v*((z+x)/y)**(1/3) for v, x, y in zip(base, w, other)]
        if all(abs(x-y) <= 1e-13*x for x, y in zip(w, nxt)):
            break
        w = nxt
    den = 1 << 160
    return [round(den*v/z) for v in w], den


def pair_test(first, second):
    """Lemma 3. Check the plane at the rational trial in all five classes."""
    s, a, u, g, *v = first
    t, b, w, h, *z = second
    joint = s*t + u*w
    weight = [joint*i*j for i in (a, M-a) for j in (b, M-b)]
    weight.append(M**4-sum(weight))
    require(min(weight) > 0 and len(v) == len(z), "reference distribution")
    nums, den = proposal(weight)
    require(len(nums) == 4 and all(type(n) is int and n > 0 for n in nums), "trial")
    # T=den^4/F, xi_i=Q_i/F.
    F = prod(den+n for n in nums) - den**4
    Q = [n*den**3 for n in nums]
    Q.append(F-sum(Q))
    require(Q[-1] > 0, "trial simplex")
    # d=exponent/M^2. Scale (1-d/2^56)^(-2^56) upward at every step.
    exponent = (g+h)*(M//2) + sum(x*y for x, y in zip(v, z))
    N, S = (M*M)<<56, 1<<192
    require(exponent < N, "exponential domain")
    bound = -((-S*N)//(N-exponent))
    for _ in range(56):
        bound = -((-bound*bound)//S)
    # C*xi_i^3 = (F+den^4)*Q_i^3 / product(F-Q_j).
    top = (F + den**4)*S*M**12
    bottom = bound*prod(F-n for n in Q[:4])
    classes = 0
    for i, (n, p) in enumerate(zip(Q, weight)):
        l, r = (F-n, den**4+n) if i < 4 else (1, 1)
        require(top*n**3*l >= bottom*p**3*r, f"plane class {i+1}")
        classes += 1
    require(classes == 5, "plane class coverage")


def check_band(band, left, right):
    xs, cols = band['nodes'], band['columns']
    records, indices = band['records'], band['indices']
    n = len(xs)-1
    require(xs[0] == 0 and xs[-1] == M and all(a < b for a, b in zip(xs, xs[1:])), "grid")
    require(len(cols) == len(xs) and len(indices) == n*(n+1)//2, "coverage")
    require(all(type(v) is int for v in xs+indices), "integer grid")
    require(all(type(v) is int for row in cols+records for v in row), "integer data")
    require(all(0 <= i < len(records) for i in indices), "record index")
    require(all(min(k, l, r) >= 0 and 2*l <= 5*M for k, l, r in cols), "concavity")
    hs = [entropy(x) for x in xs]
    logs = []
    for s, a, u, g, *_ in records:
        require(0 < s < M and 0 < a < M and 0 <= u <= min(s//2, 2*(M-s)), "labels")
        logs.append([log_bounds(v, M*M)[0] for v in (s*a, s*(M-a), M*(M-s))])

    def support(i, j):
        k, l, r = cols[j]
        return ((xs[i]-3*M//5)*B*k + (hs[i]-left)*l + (right-hs[i])*r)

    best = 1, 1
    corners = pairs = 0
    for (i, j), index in zip(combinations_with_replacement(range(n), 2), indices):
        ln1, ln2, ln3 = logs[index]
        g = records[index][3]
        for a, b in product((i, i+1), (j, j+1)):
            x, y = xs[b], xs[a]
            score = (5*M//2)*(hs[a]+hs[b]) + (M*M-x*y)*g*(B//M)
            score += 6*(x*(M-y)*ln1 + y*(M-x)*ln2 + (M-x)*(M-y)*ln3)
            gap = score-support(a, b)-support(b, a)
            slope = M*B*(cols[a][0]+cols[b][0])
            require(gap*UNIT > slope*SHIFT, "shifted corner")
            corners += 1
            if slope and gap*best[1] < slope*best[0]:
                best = gap, slope
    for i, j in combinations_with_replacement(range(len(records)), 2):
        try:
            pair_test(records[i], records[j])
        except ArithmeticError as exc:
            raise ArithmeticError(f"band {band['end']}, pair {i}, {j}") from exc
        pairs += 1
    require(corners == len(indices)*4, "corner coverage")
    require(pairs == len(records)*(len(records)+1)//2, "pair coverage")
    return best, corners, pairs


def main():
    raw = Path(__file__).with_name("two_fifths_tables.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "data digest")
    require(2*B*9 < 8*65*3**65, "log tail")
    require(B % M == 0 and M % 10**6 == 0 and LOG2+33 < B*7//10, "scales")
    bands = json.loads(raw)
    require(len(bands) == 12, "band count")
    left, corners, pairs, minimum = M*B//5000, 0, 0, UNIT
    for band in bands:
        require(type(band['end']) is int, "band endpoint")
        right = band['end']*(M*B//10**6)
        require(left < right, "empty band")
        (gap, slope), count, total = check_band(band, left, right)
        minimum = min(minimum, gap*UNIT//slope)
        pairs += total
        print(f"e <= {band['end']}/10^6: {count} corners, {total} planes, "
              f"min gap/slope >= {gap*UNIT//slope}/10^18", flush=True)
        left, corners = right, corners + count
    require(left == M*B*7//10 and corners == 76044 and pairs == 65387, "full coverage")
    require(minimum == SHIFT+1, "minimum shifted ratio")
    print(f"PASS {corners} corners and {pairs} pairs at c = {(2*UNIT//5+SHIFT)}/{UNIT}")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B certify_two_step.py")
    main()
