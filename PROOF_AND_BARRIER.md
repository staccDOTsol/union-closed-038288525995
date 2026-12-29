# Frankl's Union-Closed Sets Conjecture: Universal Barrier Lemma & Certified Rational Improvement

Date: 2026-12-29
Handle: `@staccoverflow`
Verification script: `certify_improved_bound.py` (60-digit `mpmath.iv` interval arithmetic, exit code 0 in ~10s).

## 1. Verified Baseline (Dec 2026)

- Previous world-best rigorous bound:
  `c_UC >= 1914426274833989 / 5000000000000000 = 0.3828852549667978`
  (Costa & Sadhu, Oct 2026, arXiv:2610.02295, Theorem 1.2; matching Jiang, Sep 2026, arXiv:2609.08291, `>= 0.38288525`).
- Costa-Sadhu Theorem 7.1 ceiling for product estimates `psi_j(x) psi_j(y)` with `psi_j(1) = 0`:
  `b_c = 1 - m_hat = 0.3828852599667977965582046...`
  where `x_hat = 0.6909077387254077545572611...` maximizes `J(x) = x H(x) - H(x^2)/2`,
  and `m_hat = 1/2 + J(x_hat) / log 2 = 0.6171147400332022034417954...`.

## 2. Result A: Certified Strict Improvement Over Costa-Sadhu Theorem 1.2

Using Costa-Sadhu's exact Lemma 6.1 + Lemma 6.2 framework (independent protocol `Pi_0` + Liu's Example 5 at parameter `ell_1`), we replace `(ell_0, m_0)` with exact rational parameters tuned to `g_{ell_opt}(x_hat) = 1/2` (`ell_opt = 0.7046806138326315602...`):

- `ell_1 = 3523403 / 5000000 = 0.7046806`
- `tau_1 = ell_1^2 = 12414368700409 / 25000000000000`
- `m_1 = 12342294801 / 20000000000 = 0.61711474005`
- `c_1 = 1 - m_1 = 7657705199 / 20000000000 = 0.38288525995`
- `alpha_1 = 1 / (2 m_1) + 1 / 10^11`
- `beta_1 = 1 - alpha_1`

Comparison:
- Strict gain over Costa-Sadhu Theorem 1.2: `+24916011 / 5000000000000000 = +4.9832022e-9`
- Gap remaining to `b_c`: `1.679779656e-11` (closes 99.66% of the remaining gap to the universal barrier).

### Certified Checks (`certify_improved_bound.py`, 60-digit `mpmath.iv`)

1. Exact parameter sanity: `0 < ell_1 < 1`, `0 < tau_1 < 1`, `1/2 < m_1 < 1`, `0 < alpha_1, beta_1 < 1`, `alpha_1 + beta_1 = 1`, `c_1 > 0.3828852549667978`.
2. Lemma 6.1 helper:
   - `g_1(45/64) - 1/2 = 0.016021761606 > 0` (exact rational check).
   - `W(1 + tau_1(1-2x)(1-y))(1 + tau_1(1-x)(1-2y)) - tau_1(1 - xyW) >= 0.5366675204 > 0` on `[0, 45/64]^2` (16x16 `iv` boxes).
3. Lemma 6.2 analytic tails:
   - Case 3: `8 beta_1 log 2 - 1/(2 m_1) >= 0.242130037106 > 0`.
   - Case 2: `beta_1 W_0(2) - 1/(2 m_1) >= 0.405493652469 > 0`.
   - Case 1: `(8/5) beta_1 sqrt(178/25) - 1/(2 m_1) >= 0.000002861638 > 0`.
   - Complete zero-gap `mpmath.iv` + analytic tail certification of both helper inequalities for ALL `v > 0`:
     * `W_0(v) >= (8/5) G(v)`: small tail `(0, 2^-12]` has `phi(2^-12) >= 0.3371718611 > 0`; large tail `[2, inf)` has `val(2) >= 0.1321827536 > 0`; compact middle `[2^-12, 2]` certified by 242 `iv` boxes (`min lb = 7.1373217532e-06 > 0`).
     * `G(16v) >= (178/25) G(v)`: small tail `(0, 2^-12]` has `psi(2^-12) >= 38.3641449169 > 0`; large tail `[1, inf)` has `val(1) >= 2.7599998875 > 0`; compact middle `[2^-12, 1]` certified by 242 `iv` boxes (`min lb = 1.8840054994e-04 > 0`).
4. Lemma 6.2 local strict convexity on `Q_0 = [0.31975, 0.41975]^2` (20x20 `iv` boxes):
   - `F_ss >= 0.2219908056 > 0`
   - `F_sigsig >= 0.2219908056 > 0`
   - `Hess det >= 0.0276099739 > 0`
   - Unique stationary point `s* in [0.36974898495220917157, 0.36974898495220917157]`
   - `F_0(s*, s*) >= 3.9503490574738361e-11 > 0` certified everywhere in `Q_0`.
5. Lemma 6.2 compact remainder (`2^-14 <= s <= 2`, `2^-10 <= sigma <= 32`, `s <= sigma <= 16s`):
   - 1521 positive `iv` boxes (monotonicity + 1st-order MVT), 26 `Q_0`-covered, 138 outside domain.
   - `min outside lb = 1.1595035546e-07 > 0`.

## 3. Result B: Stronger Universal Barrier Lemma (Beyond Costa-Sadhu Theorem 7.1)

Costa-Sadhu Theorem 7.1 bounds proofs that replace `H(Pi_j(0,0))` by a product `psi_j(x) psi_j(y)` with `psi_j(1) = 0`.
We prove that the SAME ceiling `b_c = 0.3828852599667977965582...` holds **without any product approximation**, for ANY convex combination `w_0 Pi_0 + sum_{j>=1} w_j Pi_j` of the independent protocol `Pi_0` with ANY conditionally i.i.d. protocols `Pi_j` (`K_j(mu) = C_3(mu)`):

1. **Three-point measure:** Fix `0 < y < 1`, `0 < eps < 1`, and `0 < eta < (1-m) eps`. Define
   `P = (1 - m - eta(1-y)) delta_0 + eta delta_y + (m - eta y) delta_1`.
   Then `P` is a probability measure on `[0, 1]` with `m(P) = m` (valid for `0 < eta < (1 - m) eps` so that all weights in `rho` below are nonnegative).
2. **Admissible `C_3(P)` coupling:** Set `Q_1 = (1 - eps) delta_0 + eps delta_y` and
   `rho = (eta/eps) Q_1^{otimes 2} + (m - eta y) delta_1^{otimes 2} + (1 - m - eta/eps + eta y) delta_0^{otimes 2}`.
   Then `rho` is a convex combination of product squares with marginal `P`, so `rho in C_3(P)`.
3. **Vanishing on every protocol `Pi_j`:** By Definition 2.1, `Pi_{1,t}(0,0) = Pi_{s,1}(0,0) = 0` and `Pi_{0,0}(0,0) = 1`.
   Hence under `rho`, every pair except `(y, y)` contributes `H(0) = 0` or `H(1) = 0`, while `(y, y)` has mass `(eta/eps) eps^2 = eta eps`. Thus
   `int int H(Pi_{1-x,1-y}(0,0)) d rho <= eta eps log 2`.
4. **Independent protocol `Pi_0`:**
   `int int H(xy) dP dP = 2 eta (m - eta y) H(y) + eta^2 H(y^2)`.
5. **Conclusion:** Dividing Liu's criterion by `eta H(y)` and letting `eta -> 0+`, then `eps -> 0+`, yields
   `2 m w_0 >= gamma > 1`, so `w_0 > 1 / (2 m)`.
   Testing `P = (1 - m/x) delta_0 + (m/x) delta_x` (`m <= x <= 1`) gives
   `w_0 H(x^2) + (1 - w_0) log 2 >= (x/m) H(x)`,
   hence `m >= m_hat = 1/2 + max_x (x H(x) - H(x^2)/2) / log 2`, i.e., `c <= b_c = 0.3828852599667977965582...`.

**Remark (also kills `C_2(P)`):** For general symmetric couplings `C_2(P)` (such as Sawin's `Pi_max`), the coupling `rho_2(0, y) = rho_2(y, 0) = eta`, `rho_2(y, y) = 0`, `rho_2(0, 0) = 1 - m - 2 eta + eta y`, `rho_2(1, 1) = m - eta y` achieves `0` on every `Pi_j`, yielding the exact same `w_0 > 1/(2m)` barrier.

## 4. Exploratory Angles Tested (Negative / Open)

- **k-fold i.i.d. union (`k = 2, 3, 4, 5, 10`):** strictly worse than `k = 2` (`k = 3` gives `c = 0.317672`; mixtures of `k=2,3` are monotonically dominated by `k=2`).
- **Tilted asymmetric coupling (`X ~ Unif(F), Y ~ mu_beta` with `mu_beta(A) propto exp(-beta |A|)`):** verified the exact first-order derivative identity `d/dbeta H(X v Y)|_{beta=0} = Cov(|Y|, log P_0(X v Y))` (`0.70935699` vs finite-diff `0.70935699` on `F(6,2)`), and confirmed the 1-coord tilt ratio exceeds `1.03` at `x = 0.618..0.90`. However, proving a coordinate-level lower bound on the conditional marginal `Q_i` of `Y` given `Y^{i-1}` in a general union-closed family remains open because future coordinates shift the tilt.
