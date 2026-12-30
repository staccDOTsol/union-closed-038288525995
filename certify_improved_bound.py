#!/usr/bin/env python3
"""Verify the numerical hypotheses for the original c_UC >= 7657705199/20000000000.

Parameters and the cutoff test use fractions. Lemmas 6.1 and 6.2 use
60-digit mpmath.iv enclosures, assuming the analytic reductions and
monotonicity in Costa-Sadhu, Section 6. Logarithms are natural. The barrier
check evaluates a single rational witness for an upper bound. The universal
barrier argument itself is in PROOF_AND_BARRIER.md.
"""
from fractions import Fraction
import sys

if __name__ == "__main__" and len(sys.argv) != 1:
    raise SystemExit("usage: python3 -I -B certify_improved_bound.py")
if not __debug__:
    raise SystemExit("assertions must be enabled")

import mpmath as mp
from mpmath import iv

mp.mp.dps = 60
iv.dps = 60

# Exact rational parameters
ELL1 = Fraction(3523403, 5000000)         # 0.7046806
TAU1 = ELL1 * ELL1
M1 = Fraction(12342294801, 20000000000)   # 0.61711474005
C1 = Fraction(1) - M1                     # 0.38288525995
EPS_A = Fraction(1, 100000000000)         # 1e-11
ALPHA1 = Fraction(1, 2) / M1 + EPS_A
BETA1 = Fraction(1) - ALPHA1

CS_BEST = Fraction(5000000000000000 - 3085573725166011, 5000000000000000)

assert 0 < ELL1 < 1
assert 0 < TAU1 < 1
assert Fraction(1, 2) < M1 < 1
assert 0 < ALPHA1 < 1 and 0 < BETA1 < 1
assert ALPHA1 + BETA1 == 1
assert C1 > CS_BEST

def iv_frac(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def finite(x):
    if not (mp.isfinite(x.a) and mp.isfinite(x.b) and x.a <= x.b):
        raise ArithmeticError(f"invalid interval {x}")
    return x

def positive(x):
    if not finite(x).a > 0:
        raise ArithmeticError(f"expected a positive lower bound, got {x}")
    return x.a

def decimal_bound(x, digits=18, *, upper=False):
    """Round a positive enclosure outwards for the printed certificate."""
    positive(x)
    scale = 10**digits
    y = x * scale
    n = int(mp.ceil(y.b) if upper else mp.floor(y.a))
    return f"{n // scale}.{n % scale:0{digits}d}"

def iv_H(x):
    """Interval binary entropy H(x) = -x log x - (1-x) log(1-x) for x strictly inside (0,1)."""
    return -x * iv.log(x) - (1 - x) * iv.log(1 - x)

def iv_G(u):
    """G(u) = e^u H(e^-u)."""
    eu = iv.exp(u)
    x = iv.exp(-u)
    return eu * iv_H(x)

def iv_W0(u, tau):
    """W0(u) = e^{2u} H(g_ell(e^-u))."""
    z = iv.exp(-u)
    q = z * z * (1 + tau * (1 - z) ** 2)
    return iv.exp(2 * u) * iv_H(q)

def iv_F0(s, sig, tau, alpha, beta, m):
    return alpha * iv_G(s + sig) - (iv_G(s) + iv_G(sig)) / (2 * m) + beta * iv.sqrt(iv_W0(s, tau) * iv_W0(sig, tau))

def iv_G_prime(u):
    x = iv.exp(-u)
    return iv_G(u) - iv.log((1 - x) / x)

def iv_G_pp(u):
    x = iv.exp(-u)
    return iv_G_prime(u) - 1 / (1 - x)

def iv_W0_prime(u, tau):
    z = iv.exp(-u)
    q = z * z * (1 + tau * (1 - z) ** 2)
    Hp = iv.log((1 - q) / q)
    return (-2 * iv.log(1 - q) + 2 * tau * (z ** 3) * (1 - z) * Hp) / (z * z)

def iv_W0_pp(u, tau):
    # W0(u) = e^{2u} H(q(u)), q = z^2(1 + tau(1-z)^2), z = e^-u
    z = iv.exp(-u)
    omz = 1 - z
    q = z * z * (1 + tau * omz * omz)
    # q'(z) = 2z(1 + tau(1-z)(1-2z)), q''(z) = 2 + 2tau(1 - 6z + 6z^2)
    qp_z = 2 * z * (1 + tau * omz * (1 - 2 * z))
    qpp_z = 2 + 2 * tau * (1 - 6 * z + 6 * z * z)
    # dq/du = -z qp_z, d2q/du2 = z qp_z + z^2 qpp_z
    qu = -z * qp_z
    quu = z * qp_z + z * z * qpp_z
    H = iv_H(q)
    Hp = iv.log((1 - q) / q)
    Hpp = -1 / (q * (1 - q))
    e2u = iv.exp(2 * u)
    # d/du [e^{2u} H(q)] = e^{2u} (2H + Hp*qu)
    # d2/du2 = e^{2u} (4H + 4 Hp qu + Hpp qu^2 + Hp quu)
    return e2u * (4 * H + 4 * Hp * qu + Hpp * qu * qu + Hp * quu)

def iv_F0_hessian(s, sig, tau, alpha, beta, m):
    Gs_pp = iv_G_pp(s)
    Gsig_pp = iv_G_pp(sig)
    Gsum_pp = iv_G_pp(s + sig)
    Ws = iv_W0(s, tau)
    Wsig = iv_W0(sig, tau)
    Ws_p = iv_W0_prime(s, tau)
    Wsig_p = iv_W0_prime(sig, tau)
    Ws_pp = iv_W0_pp(s, tau)
    Wsig_pp = iv_W0_pp(sig, tau)
    # phi(u) = sqrt(W0(u))
    ps = iv.sqrt(Ws)
    psig = iv.sqrt(Wsig)
    ps_p = Ws_p / (2 * ps)
    psig_p = Wsig_p / (2 * psig)
    ps_pp = (Ws_pp * Ws - 0.5 * Ws_p * Ws_p) / (2 * Ws * ps)
    psig_pp = (Wsig_pp * Wsig - 0.5 * Wsig_p * Wsig_p) / (2 * Wsig * psig)

    Fss = alpha * Gsum_pp - Gs_pp / (2 * m) + beta * ps_pp * psig
    Fsigsig = alpha * Gsum_pp - Gsig_pp / (2 * m) + beta * ps * psig_pp
    Fssig = alpha * Gsum_pp + beta * ps_p * psig_p
    det = Fss * Fsigsig - Fssig * Fssig
    return Fss, Fsigsig, det

def main():
    tau_iv = iv_frac(TAU1)
    m_iv = iv_frac(M1)
    a_iv = iv_frac(ALPHA1)
    b_iv = iv_frac(BETA1)
    ln2_iv = iv.log(2)

    print("=== 1. Exact rational parameter summary ===")
    print(f"ELL1   = {ELL1} = {float(ELL1):.12f}")
    print(f"TAU1   = {TAU1}")
    print(f"M1     = {M1} = {float(M1):.15f}")
    print(f"EPS_A  = {EPS_A}")
    print(f"ALPHA1 = {ALPHA1}")
    print(f"BETA1  = {BETA1}")
    print(f"C1=1-M1= {C1} = {float(C1):.15f}")
    print(f"CS_BEST= {CS_BEST} = {float(CS_BEST):.16f}")
    print(f"GAIN   = {C1 - CS_BEST} = +{float(C1 - CS_BEST):.12e}")
    # Any x in (0, 1) gives an upper bound on 1/2 - max J / log(2).
    # The root finder only proposes a witness. No optimality is inferred.
    H_mp = lambda x: -x*mp.log(x) - (1-x)*mp.log(1-x)
    Hp_mp = lambda x: mp.log((1-x)/x)
    xhat = mp.findroot(lambda x: H_mp(x) + x*Hp_mp(x) - x*Hp_mp(x**2), 0.69)
    witness = Fraction(int(xhat * 10**24), 10**24)
    assert 0 < witness < 1
    x = iv_frac(witness)
    ceiling = iv.mpf(1)/2 - (x*iv_H(x) - iv_H(x*x)/2)/ln2_iv
    positive(iv_frac(Fraction(38288526, 10**8)) - ceiling)
    print(f"bchat <= {decimal_bound(ceiling, 25, upper=True)} at x = {witness}")

    print("\n=== 2. Lemma 6.1 rational cutoff and interval helper checks ===")
    # g1(45/64) > 1/2
    x_cut = Fraction(45, 64)
    g_cut = x_cut * x_cut * (1 + TAU1 * (1 - x_cut) * (1 - x_cut))
    assert g_cut > Fraction(1, 2)
    print(f"g1(45/64) - 1/2 = {g_cut - Fraction(1, 2)} > 0")

    # Check W*(1+tau*(1-2x)(1-y))*(1+tau*(1-x)(1-2y)) - tau*(1-x*y*W) > 0 on [0, 45/64]^2
    # using a fixed dyadic interval grid
    def check_lemma61_box(x0, x1, y0, y1):
        X = iv.mpf([x0, x1])
        Y = iv.mpf([y0, y1])
        W = 1 + tau_iv * (1 - X) * (1 - Y)
        r = X * Y * W
        val = W * (1 + tau_iv * (1 - 2 * X) * (1 - Y)) * (1 + tau_iv * (1 - X) * (1 - 2 * Y)) - tau_iv * (1 - r)
        return val

    N = 16
    min_lb = iv.inf
    helper_boxes = 0
    for i in range(N):
        x0 = (mp.mpf(i) / N) * (mp.mpf(45) / 64)
        x1 = (mp.mpf(i + 1) / N) * (mp.mpf(45) / 64)
        for j in range(N):
            y0 = (mp.mpf(j) / N) * (mp.mpf(45) / 64)
            y1 = (mp.mpf(j + 1) / N) * (mp.mpf(45) / 64)
            v = check_lemma61_box(x0, x1, y0, y1)
            min_lb = min(min_lb, positive(v))
            helper_boxes += 1
    assert helper_boxes == N*N
    print(f"Lemma 6.1 helper on [0, 45/64]^2 ({helper_boxes} boxes): >= {decimal_bound(min_lb)}")

    print("\n=== 3. Lemma 6.2 analytic tail checks (Cases 1, 2, 3) ===")
    # Case 3: 8 * beta1 * log(2) > 1 / (2 * m1)
    c3 = 8 * b_iv * ln2_iv - 1 / (2 * m_iv)
    print(f"Case 3: 8*beta1*log(2) - 1/(2*m1) >= {decimal_bound(c3)}")

    # Case 2: s, sigma >= 2 => beta1 * W0(2) - 1/(2*m1) > 0
    c2 = b_iv * iv_W0(iv.mpf(2), tau_iv) - 1 / (2 * m_iv)
    print(f"Case 2: beta1*W0(2) - 1/(2*m1) >= {decimal_bound(c2)}")

    # Case 1: 8*beta1/5 * sqrt(178/25) - 1/(2*m1) > 0
    c1 = (iv.mpf(8) / 5) * b_iv * iv.sqrt(iv.mpf(178) / 25) - 1 / (2 * m_iv)
    print(f"Case 1: (8/5)*beta1*sqrt(178/25) - 1/(2*m1) >= {decimal_bound(c1)}")

    print("\n=== 3b. Complete iv + analytic tail certification of helper inequalities ===")
    def compact_helper(hi, lhs, k):
        # Both functions increase. Compare the left and right endpoints.
        stack = [(1/4096, hi)]
        boxes = splits = 0
        minimum = iv.inf
        while stack:
            a, b = stack.pop()
            diff = finite(lhs(iv.mpf(a)) - k * iv_G(iv.mpf(b)))
            if diff.a > 0:
                minimum = min(minimum, diff.a)
                boxes += 1
            else:
                mid = (a+b)/2
                assert a < mid < b and splits < 20000, f"stuck at [{a},{b}]: {diff}"
                stack.extend(((a, mid), (mid, b)))
                splits += 1
        assert boxes == 1 + splits
        return boxes, minimum

    # (A) W0(v) >= (8/5) G(v) for ALL v > 0
    k_wg = iv.mpf(8) / 5
    # Small v tail: 0 < v <= v_lo = 2^-12
    v_lo_w = iv.mpf(1) / 4096
    # For 0 < v <= v_lo_w: W0(v)/v >= 2*(-log v - log 2), G(v)/v <= 1 + e^{v_lo}(v_lo - log v)
    # phi(v) = (2 - (8/5)e^{v_lo})*(-log v) - 2*log 2 - (8/5)*(1 + v_lo*e^{v_lo})
    positive(2 - k_wg * iv.exp(v_lo_w))
    phi_at_vlo = (2 - k_wg * iv.exp(v_lo_w)) * (-iv.log(v_lo_w)) - 2 * ln2_iv - k_wg * (1 + v_lo_w * iv.exp(v_lo_w))
    print(f"  W0/G small tail (0, 2^-12]: coeff>0, phi(2^-12) >= {decimal_bound(phi_at_vlo)}")
    # Large v tail: v >= 2
    v_hi_w = iv.mpf(2)
    c_lo = 1 + tau_iv * (1 - iv.exp(-v_hi_w)) ** 2
    c_hi = 1 + tau_iv
    positive(2 * c_lo - k_wg)
    large_w = c_lo * (2 * v_hi_w - iv.log(c_hi)) - k_wg * (v_hi_w + 1)
    print(f"  W0/G large tail [2, inf): slope>0, val(2) >= {decimal_bound(large_w)}")
    boxes_w, min_lb_w = compact_helper(2, lambda a: iv_W0(a, tau_iv), k_wg)
    print(f"  W0(v) - (8/5)G(v) on [2^-12, 2]: {boxes_w} boxes, >= {decimal_bound(min_lb_w)}")

    # (B) G(16v) >= (178/25) G(v) for ALL v > 0
    k_g = iv.mpf(178) / 25
    # Small v tail: 0 < v <= v_lo_g = 2^-12 (so 16v <= 2^-8 < 1)
    v_lo_g = iv.mpf(1) / 4096
    # G(16v)/v >= 16*(1 - log(16v)), G(v)/v <= 1 + e^{v_lo}(v_lo - log v)
    positive(16 - k_g * iv.exp(v_lo_g))
    psi_at_vlo = (16 - k_g * iv.exp(v_lo_g)) * (-iv.log(v_lo_g)) + 16 * (1 - iv.log(16)) - k_g * (1 + v_lo_g * iv.exp(v_lo_g))
    print(f"  G16/G small tail (0, 2^-12]: coeff>0, psi(2^-12) >= {decimal_bound(psi_at_vlo)}")
    # Large v tail: v >= 1 (using u + 1 - e^-u <= G(u) <= u + 1)
    v_hi_g = iv.mpf(1)
    positive(16 - k_g)
    large_g = (16 * v_hi_g + 1 - iv.exp(-16 * v_hi_g)) - k_g * (v_hi_g + 1)
    print(f"  G16/G large tail [1, inf): slope>0, val(1) >= {decimal_bound(large_g)}")
    boxes_g, min_lb_g = compact_helper(1, lambda a: iv_G(16*a), k_g)
    print(f"  G(16v) - (178/25)G(v) on [2^-12, 1]: {boxes_g} boxes, >= {decimal_bound(min_lb_g)}")

    print("\n=== 4. Lemma 6.2 local strict convexity around diagonal minimum ===")
    # Enclose each rational cell outwards. Keep the *exact* endpoints for
    # deciding which boxes below may rely on this convexity certificate.
    q_lo, q_hi = Fraction(31975, 100000), Fraction(41975, 100000)
    M_hess = 20
    edges = [iv_frac(q_lo + (q_hi - q_lo)*i/M_hess) for i in range(M_hess+1)]
    cells = [iv.mpf([a.a, b.b]) for a, b in zip(edges, edges[1:])]
    min_fss = min_fsigsig = min_det = iv.inf
    hessian_boxes = 0
    for s in cells:
        for g in cells:
            Fss, Fsigsig, det = iv_F0_hessian(s, g, tau_iv, a_iv, b_iv, m_iv)
            min_fss = min(min_fss, positive(Fss))
            min_fsigsig = min(min_fsigsig, positive(Fsigsig))
            min_det = min(min_det, positive(det))
            hessian_boxes += 1
    assert hessian_boxes == M_hess*M_hess
    print(f"Q0 = [{q_lo}, {q_hi}]^2 ({hessian_boxes} boxes):")
    print(f"  F_ss     >= {decimal_bound(min_fss)}")
    print(f"  F_sigsig >= {decimal_bound(min_fsigsig)}")
    print(f"  Hess det >= {decimal_bound(min_det)}")

    # By symmetry, a zero of d/ds F0(s,s) yields a stationary point.
    def iv_diag_deriv(s):
        return 2 * a_iv * iv_G_prime(2 * s) - iv_G_prime(s) / m_iv + b_iv * iv_W0_prime(s, tau_iv)

    lo, hi = q_lo, q_hi
    positive(-iv_diag_deriv(iv_frac(lo)))
    positive(iv_diag_deriv(iv_frac(hi)))
    bisections = 0
    for _ in range(80):
        mid = (lo + hi) / 2
        dm = finite(iv_diag_deriv(iv_frac(mid)))
        if dm.b < 0:
            lo = mid
        elif dm.a > 0:
            hi = mid
        else:
            raise ArithmeticError(f"unresolved derivative sign at {mid}: {dm}")
        bisections += 1
    s_star = iv.mpf([iv_frac(lo).a, iv_frac(hi).b])
    F_min_iv = iv_F0(s_star, s_star, tau_iv, a_iv, b_iv, m_iv)
    print(f"  stationary point s* in [{decimal_bound(s_star, 24)}, {decimal_bound(s_star, 24, upper=True)}]")
    print(f"  F0(s, sigma) >= {decimal_bound(F_min_iv, 27)} in Q0")

    print("\n=== 5. Branch-and-bound iv check of F0(s, sigma) outside Q0 ===")
    # Use monotonicity of G and W0 (both strictly increasing, proved analytically in Sec 6):
    # On any box [s0, s1] x [sig0, sig1]:
    #   F0(s, sig) >= alpha1*G(s0+sig0) - (G(s1)+G(sig1))/(2*m1) + beta1*sqrt(W0(s0)*W0(sig0))
    # AND using D = G(s)+G(sig)-G(s+sig) < 1:
    #   F0(s, sig) >= eps_a*G(s0+sig0) - 1/(2*m1) + beta1*sqrt(W0(s0)*W0(sig0))
    eps_iv = iv_frac(EPS_A)

    def inside_Q0(s0, s1, g0, g1):
        # Fraction compares to the exact rational value of each float.
        return min(s0, g0) >= q_lo and max(s1, g1) <= q_hi

    def lb_F0_box(s0, s1, g0, g1):
        S0 = iv.mpf(s0); S1 = iv.mpf(s1)
        G0 = iv.mpf(g0); G1 = iv.mpf(g1)
        # Fast Bound 1: monotonicity (for large margins)
        Gsum0 = iv_G(S0 + G0)
        Gs1 = iv_G(S1); Gg1 = iv_G(G1)
        Ws0 = iv_W0(S0, tau_iv); Wg0 = iv_W0(G0, tau_iv)
        b1 = a_iv * Gsum0 - (Gs1 + Gg1) / (2 * m_iv) + b_iv * iv.sqrt(Ws0 * Wg0)
        b2 = eps_iv * Gsum0 - 1 / (2 * m_iv) + b_iv * iv.sqrt(Ws0 * Wg0)
        best = max(finite(b1).a, finite(b2).a)
        if best > 0:
            return best
        # Bound 3: 1st-order mean-value theorem around center (sm, gm)
        # Evaluate the distance to *both* endpoints from the actual
        # center, with outward rounding. A binary64 half-width can fall short.
        Sm = (S0 + S1) / 2
        Gm = (G0 + G1) / 2
        ds = max((Sm - S0).b, (S1 - Sm).b)
        dg = max((Gm - G0).b, (G1 - Gm).b)
        fc = iv_F0(Sm, Gm, tau_iv, a_iv, b_iv, m_iv)
        S_iv = iv.mpf([s0, s1]); G_iv = iv.mpf([g0, g1])
        Gsum_p = iv_G_prime(S_iv + G_iv)
        Gs_p = iv_G_prime(S_iv)
        Gg_p = iv_G_prime(G_iv)
        Ws = iv_W0(S_iv, tau_iv); Wg = iv_W0(G_iv, tau_iv)
        Wsp = iv_W0_prime(S_iv, tau_iv); Wgp = iv_W0_prime(G_iv, tau_iv)
        dW = iv.sqrt(Wg / Ws) * (Wsp / 2)
        dWg = iv.sqrt(Ws / Wg) * (Wgp / 2)
        Fs = a_iv * Gsum_p - Gs_p / (2 * m_iv) + b_iv * dW
        Fg = a_iv * Gsum_p - Gg_p / (2 * m_iv) + b_iv * dWg
        rad = abs(finite(Fs)).b * ds + abs(finite(Fg)).b * dg
        return max(best, finite(fc - rad).a)

    # Cover s in [2^-14, 2], sigma in [2^-10, 32], with s <= sigma and sigma <= 16*s
    # Binary64 grid values are shared endpoints, proposed with mp.power
    # to avoid platform libm variation. Scaling by 16 is exact here.
    s_edges = [float(mp.power(2, -14 + 15*k/16)) for k in range(17)]
    g_edges = [16*s for s in s_edges]
    assert s_edges[0] == 2**-14 and s_edges[-1] == 2
    assert g_edges[0] == 2**-10 and g_edges[-1] == 32
    assert all(a < b for a, b in zip(s_edges, s_edges[1:]))
    stack = [(s0, s1, g0, g1) for s0, s1 in zip(s_edges, s_edges[1:])
             for g0, g1 in zip(g_edges, g_edges[1:])]
    initial = len(stack)
    assert initial == 256
    certified_boxes = q0_boxes = outside = splits = 0
    min_outside_lb = iv.inf
    max_boxes = 40000

    while stack:
        s0, s1, g0, g1 = stack.pop()
        if g1 < s0 or g0 > 16.0 * s1:
            outside += 1
            continue
        if inside_Q0(s0, s1, g0, g1):
            q0_boxes += 1
            continue
        lb_iv = lb_F0_box(s0, s1, g0, g1)
        if lb_iv > 0:
            certified_boxes += 1
            min_outside_lb = min(min_outside_lb, lb_iv)
            continue
        if initial + splits >= max_boxes:
            raise ArithmeticError(f"exceeded {max_boxes} boxes at s=[{s0},{s1}] sig=[{g0},{g1}] lb={lb_iv}")
        splits += 1
        # Split along wider relative dimension
        if (s1 - s0) / s0 >= (g1 - g0) / g0:
            sm = 0.5 * (s0 + s1)
            assert s0 < sm < s1
            stack.append((s0, sm, g0, g1))
            stack.append((sm, s1, g0, g1))
        else:
            gm = 0.5 * (g0 + g1)
            assert g0 < gm < g1
            stack.append((s0, s1, g0, gm))
            stack.append((s0, s1, gm, g1))

    assert certified_boxes + q0_boxes + outside == initial + splits
    counts = (helper_boxes, boxes_w, boxes_g, hessian_boxes, bisections,
              certified_boxes, q0_boxes, outside, splits)
    assert counts == (256, 242, 242, 400, 80, 1521, 26, 298, 1589), counts
    print("Compact domain (2^-14 <= s <= 2, 2^-10 <= sigma <= 32, s <= sigma <= 16s)")
    print(f"  F0 outside Q0 >= {decimal_bound(min_outside_lb, 24)}")
    print(f"COUNTS helper={helper_boxes} w={boxes_w} g={boxes_g} hessian={hessian_boxes} "
          f"bisections={bisections} positive={certified_boxes} q0={q0_boxes} outside={outside} splits={splits}")
    print(f"\nALL CHECKS PASSED: c_UC >= {C1} = {float(C1):.15f}")

if __name__ == "__main__":
    main()
