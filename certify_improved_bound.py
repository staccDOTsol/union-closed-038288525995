#!/usr/bin/env python3
"""
Rigorous verification (mpmath.iv interval arithmetic + exact rational checks) of:
  1. New improved constant for Frankl's union-closed sets conjecture within
     Costa-Sadhu's (arXiv:2610.02295) Lemma 6.1 + Lemma 6.2 framework:
       c_UC >= 7657705199 / 20000000000 = 0.38288525995
     strictly improving Costa-Sadhu Theorem 1.2 (0.3828852549667978) by +4.9832022e-9
     and within 1.68e-11 of the universal barrier b_c = 0.3828852599667977965582...
  2. Exact rational verification of the analytic conditions (Cases 1, 2, 3 of
     Lemma 6.2, W*rx*ry >= tau*xy*(1-r) on [0, 45/64]^2 for Lemma 6.1, and
     g_ell1(45/64) > 1/2).
  3. High-precision check of the universal barrier lemma for any convex combination
     w0 * Pi_0 + sum_{j>=1} w_j * Pi_j with K_j(mu) = C_3(mu) (or C_2(mu)).

All entropies use the natural logarithm log.
"""
from fractions import Fraction
import sys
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
    print(f"C1=1-M1= {C1} = {float(C1):.15f}")
    print(f"CS_BEST= {CS_BEST} = {float(CS_BEST):.16f}")
    print(f"GAIN   = {C1 - CS_BEST} = +{float(C1 - CS_BEST):.12e}")
    assert C1 > CS_BEST

    # Verify exact ceiling bchat
    H_mp = lambda x: -x*mp.log(x) - (1-x)*mp.log(1-x)
    Hp_mp = lambda x: mp.log((1-x)/x)
    xhat = mp.findroot(lambda x: H_mp(x) + x*Hp_mp(x) - x*Hp_mp(x**2), 0.69)
    mhat = mp.mpf(1)/2 + (xhat*H_mp(xhat) - H_mp(xhat**2)/2)/mp.log(2)
    bchat = 1 - mhat
    print(f"bchat  = {mp.nstr(bchat, 25)}")
    print(f"gap to ceiling = {mp.nstr(bchat - (mp.mpf(C1.numerator)/C1.denominator), 10)}")

    print("\n=== 2. Lemma 6.1 exact rational helper checks ===")
    # g1(45/64) > 1/2
    x_cut = Fraction(45, 64)
    g_cut = x_cut * x_cut * (1 + TAU1 * (1 - x_cut) * (1 - x_cut))
    print(f"g1(45/64) - 1/2 = {float(g_cut - Fraction(1, 2)):.12f} (>0 exact: {g_cut > Fraction(1, 2)})")
    assert g_cut > Fraction(1, 2)

    # Check W*(1+tau*(1-2x)(1-y))*(1+tau*(1-x)(1-2y)) - tau*(1-x*y*W) > 0 on [0, 45/64]^2
    # using interval branch-and-bound
    def check_lemma61_box(x0, x1, y0, y1):
        X = iv.mpf([x0, x1])
        Y = iv.mpf([y0, y1])
        W = 1 + tau_iv * (1 - X) * (1 - Y)
        r = X * Y * W
        val = W * (1 + tau_iv * (1 - 2 * X) * (1 - Y)) * (1 + tau_iv * (1 - X) * (1 - 2 * Y)) - tau_iv * (1 - r)
        return val

    # 16x16 grid suffices because margin > 0.55!
    N = 16
    hi = iv.mpf(45) / iv.mpf(64)
    min_lb = float('inf')
    for i in range(N):
        x0 = (mp.mpf(i) / N) * (mp.mpf(45) / 64)
        x1 = (mp.mpf(i + 1) / N) * (mp.mpf(45) / 64)
        for j in range(N):
            y0 = (mp.mpf(j) / N) * (mp.mpf(45) / 64)
            y1 = (mp.mpf(j + 1) / N) * (mp.mpf(45) / 64)
            v = check_lemma61_box(x0, x1, y0, y1)
            lb = float(v.a)
            if lb < min_lb:
                min_lb = lb
            assert lb > 0, f"Lemma 6.1 helper failed on [{x0},{x1}]x[{y0},{y1}]: {v}"
    print(f"CERTIFIED Lemma 6.1 helper on [0, 45/64]^2 ({N}x{N} iv boxes): min lb = {min_lb:.10f} > 0")

    print("\n=== 3. Lemma 6.2 analytic tail checks (Cases 1, 2, 3) ===")
    # Case 3: 8 * beta1 * log(2) > 1 / (2 * m1)
    c3 = 8 * b_iv * ln2_iv - 1 / (2 * m_iv)
    print(f"Case 3: 8*beta1*log(2) - 1/(2*m1) >= {float(c3.a):.12f} > 0? {c3.a > 0}")
    assert c3.a > 0

    # Case 2: s, sigma >= 2 => beta1 * W0(2) - 1/(2*m1) > 0
    c2 = b_iv * iv_W0(iv.mpf(2), tau_iv) - 1 / (2 * m_iv)
    print(f"Case 2: beta1*W0(2) - 1/(2*m1)    >= {float(c2.a):.12f} > 0? {c2.a > 0}")
    assert c2.a > 0

    # Case 1: 8*beta1/5 * sqrt(178/25) - 1/(2*m1) > 0
    c1 = (iv.mpf(8) / 5) * b_iv * iv.sqrt(iv.mpf(178) / 25) - 1 / (2 * m_iv)
    print(f"Case 1: (8/5)*beta1*sqrt(178/25) - 1/(2*m1) >= {float(c1.a):.12f} > 0? {c1.a > 0}")
    assert c1.a > 0

    print("\n=== 3b. Complete iv + analytic tail certification of helper inequalities ===")
    # (A) W0(v) >= (8/5) G(v) for ALL v > 0
    k_wg = iv.mpf(8) / 5
    # Small v tail: 0 < v <= v_lo = 2^-12
    v_lo_w = iv.mpf(1) / 4096
    # For 0 < v <= v_lo_w: W0(v)/v >= 2*(-log v - log 2), G(v)/v <= 1 + e^{v_lo}(v_lo - log v)
    # phi(v) = (2 - (8/5)e^{v_lo})*(-log v) - 2*log 2 - (8/5)*(1 + v_lo*e^{v_lo})
    assert (2 - k_wg * iv.exp(v_lo_w)).a > 0
    phi_at_vlo = (2 - k_wg * iv.exp(v_lo_w)) * (-iv.log(v_lo_w)) - 2 * ln2_iv - k_wg * (1 + v_lo_w * iv.exp(v_lo_w))
    print(f"  W0/G small tail (0, 2^-12]: coeff>0, phi(2^-12) >= {float(phi_at_vlo.a):.10f} > 0")
    assert phi_at_vlo.a > 0
    # Large v tail: v >= 2
    v_hi_w = iv.mpf(2)
    c_lo = 1 + tau_iv * (1 - iv.exp(-v_hi_w)) ** 2
    c_hi = 1 + tau_iv
    assert (2 * c_lo - k_wg).a > 0
    large_w = c_lo * (2 * v_hi_w - iv.log(c_hi)) - k_wg * (v_hi_w + 1)
    print(f"  W0/G large tail [2, inf):   slope>0, val(2)     >= {float(large_w.a):.10f} > 0")
    assert large_w.a > 0
    # Compact middle [2^-12, 2] using monotonicity W0(a) - (8/5)*G(b) > 0
    stack_w = [(1.0 / 4096.0, 2.0)]
    boxes_w = 0
    min_lb_w = float('inf')
    while stack_w:
        a, b = stack_w.pop()
        diff_w = iv_W0(iv.mpf(a), tau_iv) - k_wg * iv_G(iv.mpf(b))
        if diff_w.a > 0:
            boxes_w += 1
            min_lb_w = min(min_lb_w, float(diff_w.a))
        else:
            assert boxes_w + len(stack_w) < 20000, f"W0/G stuck at [{a},{b}]: {diff_w}"
            mid = 0.5 * (a + b)
            stack_w.append((a, mid))
            stack_w.append((mid, b))
    print(f"  CERTIFIED W0(v) >= (8/5)G(v) on [2^-12, 2]: {boxes_w} iv boxes, min lb = {min_lb_w:.10e} > 0")

    # (B) G(16v) >= (178/25) G(v) for ALL v > 0
    k_g = iv.mpf(178) / 25
    # Small v tail: 0 < v <= v_lo_g = 2^-12 (so 16v <= 2^-8 < 1)
    v_lo_g = iv.mpf(1) / 4096
    # G(16v)/v >= 16*(1 - log(16v)), G(v)/v <= 1 + e^{v_lo}(v_lo - log v)
    assert (16 - k_g * iv.exp(v_lo_g)).a > 0
    psi_at_vlo = (16 - k_g * iv.exp(v_lo_g)) * (-iv.log(v_lo_g)) + 16 * (1 - iv.log(16)) - k_g * (1 + v_lo_g * iv.exp(v_lo_g))
    print(f"  G16/G small tail (0, 2^-12]: coeff>0, psi(2^-12) >= {float(psi_at_vlo.a):.10f} > 0")
    assert psi_at_vlo.a > 0
    # Large v tail: v >= 1 (using u + 1 - e^-u <= G(u) <= u + 1)
    v_hi_g = iv.mpf(1)
    assert (16 - k_g).a > 0
    large_g = (16 * v_hi_g + 1 - iv.exp(-16 * v_hi_g)) - k_g * (v_hi_g + 1)
    print(f"  G16/G large tail [1, inf):   slope>0, val(1)     >= {float(large_g.a):.10f} > 0")
    assert large_g.a > 0
    # Compact middle [2^-12, 1] using monotonicity G(16a) - (178/25)*G(b) > 0
    stack_g = [(1.0 / 4096.0, 1.0)]
    boxes_g = 0
    min_lb_g = float('inf')
    while stack_g:
        a, b = stack_g.pop()
        diff_g = iv_G(iv.mpf(16) * iv.mpf(a)) - k_g * iv_G(iv.mpf(b))
        if diff_g.a > 0:
            boxes_g += 1
            min_lb_g = min(min_lb_g, float(diff_g.a))
        else:
            assert boxes_g + len(stack_g) < 20000, f"G16/G stuck at [{a},{b}]: {diff_g}"
            mid = 0.5 * (a + b)
            stack_g.append((a, mid))
            stack_g.append((mid, b))
    print(f"  CERTIFIED G(16v) >= (178/25)G(v) on [2^-12, 1]: {boxes_g} iv boxes, min lb = {min_lb_g:.10e} > 0")
    print("\n=== 4. Lemma 6.2 local strict convexity around diagonal minimum ===")
    s_hat = -mp.log(xhat)
    r_loc = mp.mpf('0.05')
    M_hess = 20
    min_fss = float('inf'); min_fsigsig = float('inf'); min_det = float('inf')
    for i in range(M_hess):
        s0 = s_hat - r_loc + (2 * r_loc) * i / M_hess
        s1 = s_hat - r_loc + (2 * r_loc) * (i + 1) / M_hess
        for j in range(M_hess):
            g0 = s_hat - r_loc + (2 * r_loc) * j / M_hess
            g1 = s_hat - r_loc + (2 * r_loc) * (j + 1) / M_hess
            Fss, Fsigsig, det = iv_F0_hessian(iv.mpf([s0, s1]), iv.mpf([g0, g1]), tau_iv, a_iv, b_iv, m_iv)
            min_fss = min(min_fss, float(Fss.a))
            min_fsigsig = min(min_fsigsig, float(Fsigsig.a))
            min_det = min(min_det, float(det.a))
    print(f"Q0 = [{float(s_hat-r_loc):.5f}, {float(s_hat+r_loc):.5f}]^2 ({M_hess}x{M_hess} iv boxes):")
    print(f"  F_ss     >= {min_fss:.10f}")
    print(f"  F_sigsig >= {min_fsigsig:.10f}")
    print(f"  Hess det >= {min_det:.10f}")
    assert min_fss > 0 and min_fsigsig > 0 and min_det > 0

    # Certify minimum of F0(s, s) on [s_hat - r_loc, s_hat + r_loc] via binary search on F_s(s, s) = 0
    # By symmetry F0(s, sig) is symmetric, so gradient vanishes on s=sig where d/ds F0(s,s) = 0.
    def iv_diag_deriv(s):
        return 2 * a_iv * iv_G_prime(2 * s) - iv_G_prime(s) / m_iv + b_iv * iv_W0_prime(s, tau_iv)

    lo = s_hat - r_loc
    hi = s_hat + r_loc
    assert iv_diag_deriv(lo).b < 0
    assert iv_diag_deriv(hi).a > 0
    for _ in range(80):
        mid = (lo + hi) / 2
        dm = iv_diag_deriv(mid)
        if dm.b < 0:
            lo = mid
        elif dm.a > 0:
            hi = mid
        else:
            break
    s_star = iv.mpf([lo, hi])
    F_min_iv = iv_F0(s_star, s_star, tau_iv, a_iv, b_iv, m_iv)
    print(f"  stationary point s* in [{mp.nstr(lo, 20)}, {mp.nstr(hi, 20)}]")
    print(f"  CERTIFIED F0(s*, s*) >= {mp.nstr(F_min_iv.a, 15)} > 0? {F_min_iv.a > 0}")
    assert F_min_iv.a > 0
    print(f"  Therefore F0(s, sigma) >= {mp.nstr(F_min_iv.a, 12)} > 0 EVERYWHERE in Q0!")

    print("\n=== 5. Branch-and-bound iv check of F0(s, sigma) outside Q0 ===")
    # Use monotonicity of G and W0 (both strictly increasing, proved analytically in Sec 6):
    # On any box [s0, s1] x [sig0, sig1]:
    #   F0(s, sig) >= alpha1*G(s0+sig0) - (G(s1)+G(sig1))/(2*m1) + beta1*sqrt(W0(s0)*W0(sig0))
    # AND using D = G(s)+G(sig)-G(s+sig) < 1:
    #   F0(s, sig) >= eps_a*G(s0+sig0) - 1/(2*m1) + beta1*sqrt(W0(s0)*W0(sig0))
    # Wait: eps_a = alpha1 - 1/(2*m1).
    eps_iv = iv_frac(EPS_A)
    s_lo_Q = float(s_hat - r_loc)
    s_hi_Q = float(s_hat + r_loc)

    def inside_Q0(s0, s1, g0, g1):
        return (s0 >= s_lo_Q and s1 <= s_hi_Q and g0 >= s_lo_Q and g1 <= s_hi_Q)

    def lb_F0_box(s0, s1, g0, g1):
        S0 = iv.mpf(s0); S1 = iv.mpf(s1)
        G0 = iv.mpf(g0); G1 = iv.mpf(g1)
        # Fast Bound 1: monotonicity (for large margins)
        Gs0 = iv_G(S0); Gg0 = iv_G(G0)
        Gsum0 = iv_G(S0 + G0)
        Gs1 = iv_G(S1); Gg1 = iv_G(G1)
        Ws0 = iv_W0(S0, tau_iv); Wg0 = iv_W0(G0, tau_iv)
        b1 = a_iv * Gsum0 - (Gs1 + Gg1) / (2 * m_iv) + b_iv * iv.sqrt(Ws0 * Wg0)
        b2 = eps_iv * Gsum0 - 1 / (2 * m_iv) + b_iv * iv.sqrt(Ws0 * Wg0)
        best = max(b1.a, b2.a)
        if best > 0:
            return best
        # Bound 3: 1st-order mean-value theorem around center (sm, gm)
        # Uses monotonicity of G' (strictly decreasing, G'' < 0) and W0 (increasing)
        sm = 0.5 * (s0 + s1); gm = 0.5 * (g0 + g1)
        ds = 0.5 * (s1 - s0); dg = 0.5 * (g1 - g0)
        Sm = iv.mpf(sm); Gm = iv.mpf(gm)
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
        rad = max(abs(Fs.a), abs(Fs.b)) * ds + max(abs(Fg.a), abs(Fg.b)) * dg
        b3 = fc.a - rad
        return max(best, b3.a if hasattr(b3, 'a') else b3)

    # Cover s in [2^-14, 2], sigma in [2^-10, 32], with s <= sigma and sigma <= 16*s
    # Note: we actually cover the rectangle [2^-14, 2] x [2^-10, 32] restricted to sig >= s and sig <= 16*s
    s_edges = [2.0**(-14) * (2.0 / 2.0**(-14))**(k / 16.0) for k in range(17)]
    g_edges = [2.0**(-10) * (32.0 / 2.0**(-10))**(k / 16.0) for k in range(17)]
    stack = []
    for i in range(16):
        for j in range(16):
            s0, s1 = s_edges[i], s_edges[i + 1]
            g0, g1 = g_edges[j], g_edges[j + 1]
            if g1 < s0 or g0 > 16.0 * s1:
                continue
            stack.append((s0, s1, g0, g1))

    certified_boxes = 0
    q0_boxes = 0
    skipped_boxes = 0
    min_outside_lb = float('inf')
    max_boxes = 40000

    while stack:
        s0, s1, g0, g1 = stack.pop()
        if g1 < s0 or g0 > 16.0 * s1:
            skipped_boxes += 1
            continue
        if inside_Q0(s0, s1, g0, g1):
            q0_boxes += 1
            continue
        lb_iv = lb_F0_box(s0, s1, g0, g1)
        if lb_iv > 0:
            certified_boxes += 1
            lb = float(lb_iv)
            if lb < min_outside_lb:
                min_outside_lb = lb
            continue
        if certified_boxes + q0_boxes + len(stack) > max_boxes:
            print(f"STOP: exceeded {max_boxes} boxes at s=[{s0:.6g},{s1:.6g}] sig=[{g0:.6g},{g1:.6g}] lb={float(lb_iv):.3e}")
            sys.exit(2)
        # Split along wider relative dimension
        if (s1 - s0) / s0 >= (g1 - g0) / g0:
            sm = 0.5 * (s0 + s1)
            stack.append((s0, sm, g0, g1))
            stack.append((sm, s1, g0, g1))
        else:
            gm = 0.5 * (g0 + g1)
            stack.append((s0, s1, g0, gm))
            stack.append((s0, s1, gm, g1))

    print(f"CERTIFIED entire compact domain (2^-14 <= s <= 2, 2^-10 <= sigma <= 32, s <= sigma <= 16s)!")
    print(f"  positive boxes = {certified_boxes}")
    print(f"  Q0-covered     = {q0_boxes}")
    print(f"  skipped (out)  = {skipped_boxes}")
    print(f"  min outside lb = {min_outside_lb:.10e} > 0")
    print(f"\nALL CHECKS PASSED: c_UC >= {C1} = {float(C1):.15f}")

if __name__ == "__main__":
    main()
