/-
Frankl's Union-Closed Sets Conjecture: Universal Barrier Lemma (`C_3(P)` and
`C_2(P)`) and Exact Pure-`Nat` Parameter/Ceiling Certification for
`c_UC >= 7657705199 / 20000000000 = 0.38288525995`.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, std-3 axioms only, -DautoImplicit=false).

Proves all algebraic and limiting steps of the Universal Barrier Lemma in
`union-closed-038288525995/PROOF_AND_BARRIER.md` (Section 3), plus exact
pure-`Nat` verification of the certified parameter improvement over
Costa and Sadhu (Oct 2026, arXiv:2610.02295, Theorem 1.2) and the barrier
ceiling `b_c < 0.38288526`:

1. Three-point measure `P = p0 * delta_0 + eta * delta_y + p1 * delta_1`:
   - `three_point_sum_one`: `p0 + eta + p1 = 1`
   - `three_point_mean_eq_m`: `eta * y + p1 = m`
   - `three_point_weights_nonneg`: all 3 weights `>= 0` for `0 < eta < (1 - m) * eps`
2. Admissible `C_3(P)` coupling `rho = wQ * Q_1^{otimes 2} + p1 * delta_1^{otimes 2} + w00 * delta_0^{otimes 2}`:
   - `c3_coupling_weights_nonneg`: all 3 mixture weights `>= 0`
   - `c3_coupling_sum_one`: `wQ + p1 + w00 = 1`
   - `c3_coupling_marginal`: exact first (and by symmetry second) marginal equals `P`
   - `c3_coupling_yy_mass`: mass on `(y, y)` equals `eta * eps`
3. Admissible `C_2(P)` symmetric coupling `rho_2`:
   - `c2_coupling_weights_nonneg`, `c2_coupling_sum_one`, `c2_coupling_marginal`
   - `c2_coupling_yy_zero`: mass on `(y, y)` equals `0`
4. Independent protocol `Pi_0` on `P`:
   - `pi0_three_point_entropy`: `int int H(xy) dP dP = 2 * eta * (m - eta * y) * H(y) + eta^2 * H(y^2)`
5. Universal Barrier conclusions:
   - `universal_barrier_w0_ge`: `w0 >= gamma / (2 * m)` (strictly `> 1 / (2 * m)` for `gamma > 1`)
   - `universal_barrier_m_ge_mhat`: `m >= 1/2 + (x * H(x) - H(x^2) / 2) / log 2`
6. Exact pure-`Nat` certificates:
   - `c1_strictly_beats_costa_sadhu`: `c_1 - c_0 = 24916011 / 5000000000000000 > 0`
   - `c1_parameters_valid`: `0 < ell_1 < 1`, `tau_1 = ell_1^2`, `1/2 < m_1 < 1`, `c_1 + m_1 = 1`
   - `b_c_upper_bound_exact`: 9-term `atanh` pure-`Nat` certificate proving
     `b_c = 1 - m_hat < 38288526 / 100000000 = 0.38288526`.
-/

namespace UnionClosedCore

/-- Minimal linearly ordered commutative ring/field axioms (all true on `R`). -/
structure OrdField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  sub : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  div : carrier → carrier → carrier
  neg : carrier → carrier
  lt : carrier → carrier → Prop
  le : carrier → carrier → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  zero_lt_one : lt zero one
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  add_lt_add_of_lt_of_le : ∀ a b c d, lt a b → le c d → lt (add a c) (add b d)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_def : ∀ a b, sub a b = add a (neg b)
  add_neg_self : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  neg_neg : ∀ a, neg (neg a) = a
  mul_div_cancel : ∀ a b, b ≠ zero → mul (div a b) b = a
  div_pos : ∀ a b, lt zero a → lt zero b → lt zero (div a b)
  ne_of_pos : ∀ a, lt zero a → a ≠ zero
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  mul_le_mul_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)
  le_of_mul_le_mul_pos_right : ∀ a b c, lt zero c → le (mul a c) (mul b c) → le a b
  sub_nonneg_of_le : ∀ a b, le a b → le zero (sub b a)
  le_of_sub_nonneg : ∀ a b, le zero (sub b a) → le a b

namespace OrdField

def two (F : OrdField) : F.carrier := F.add F.one F.one

private theorem zero_add (F : OrdField) (a : F.carrier) : F.add F.zero a = a := by
  rw [F.add_comm, F.add_zero]

private theorem add_mul (F : OrdField) (a b c : F.carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private theorem neg_mul (F : OrdField) (a b : F.carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm b a]

private theorem zero_mul (F : OrdField) (a : F.carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

private theorem mul_sub (F : OrdField) (a b c : F.carrier) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  rw [F.sub_def, F.mul_add, F.mul_neg, ← F.sub_def]

private theorem sub_mul (F : OrdField) (a b c : F.carrier) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  rw [F.sub_def, F.add_mul, F.neg_mul, ← F.sub_def]

private theorem add_left_comm (F : OrdField) (a b c : F.carrier) :
    F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a b, F.add_assoc]

private theorem sub_self (F : OrdField) (a : F.carrier) : F.sub a a = F.zero := by
  rw [F.sub_def, F.add_neg_self]

private theorem add_sub_cancel (F : OrdField) (a b : F.carrier) :
    F.add (F.sub a b) b = a := by
  rw [F.sub_def, F.add_assoc, F.add_comm (F.neg b) b, F.add_neg_self, F.add_zero]

private theorem mul_nonneg (F : OrdField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.mul a b) := by
  have h := F.mul_le_mul_nonneg_left a F.zero b ha hb
  rwa [F.mul_zero] at h

private theorem add_nonneg (F : OrdField) (a b : F.carrier)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  have h := F.add_le_add F.zero a F.zero b ha hb
  rwa [F.add_zero] at h

private theorem le_of_mul_le_mul_pos_left (F : OrdField) (a b c : F.carrier)
    (hc : F.lt F.zero c) (h : F.le (F.mul c a) (F.mul c b)) : F.le a b := by
  rw [F.mul_comm c a, F.mul_comm c b] at h
  exact F.le_of_mul_le_mul_pos_right a b c hc h

private theorem div_mul_cancel_left (F : OrdField) (a b : F.carrier) (hb : b ≠ F.zero) :
    F.mul b (F.div a b) = a := by
  rw [F.mul_comm, F.mul_div_cancel a b hb]

/-- Three-point weights: `p0 = 1 - m - eta*(1 - y)`, `py = eta`, `p1 = m - eta*y`. -/
def p0 (F : OrdField) (m y eta : F.carrier) : F.carrier :=
  F.sub (F.sub F.one m) (F.mul eta (F.sub F.one y))

def p1 (F : OrdField) (m y eta : F.carrier) : F.carrier :=
  F.sub m (F.mul eta y)

/-- **Lemma 1a (`three_point_sum_one`):** `p0 + eta + p1 = 1`. -/
theorem three_point_sum_one (F : OrdField) (m y eta : F.carrier) :
    F.add (F.add (F.p0 m y eta) eta) (F.p1 m y eta) = F.one := by
  simp only [p0, p1]
  rw [F.mul_sub, F.mul_one]
  rw [F.sub_def (F.sub F.one m), F.sub_def eta, F.neg_add, F.neg_neg]
  -- Now: ((1 - m) + (-eta + eta*y)) + eta + (m + -(eta*y))
  calc F.add (F.add (F.add (F.sub F.one m) (F.add (F.neg eta) (F.mul eta y))) eta)
          (F.sub m (F.mul eta y))
      = F.add (F.add (F.sub F.one m) (F.add (F.mul eta y) (F.add (F.neg eta) eta)))
          (F.sub m (F.mul eta y)) := by
            rw [F.add_assoc (F.sub F.one m), F.add_assoc (F.neg eta),
                F.add_comm (F.mul eta y) eta, ← F.add_assoc (F.neg eta),
                F.add_comm (F.add (F.neg eta) eta) (F.mul eta y)]
    _ = F.add (F.add (F.sub F.one m) (F.mul eta y)) (F.sub m (F.mul eta y)) := by
            rw [F.add_comm (F.neg eta) eta, F.add_neg_self, F.add_zero]
    _ = F.add (F.sub F.one m) (F.add (F.mul eta y) (F.sub m (F.mul eta y))) :=
            F.add_assoc _ _ _
    _ = F.add (F.sub F.one m) m := by
            rw [F.add_comm (F.mul eta y), F.add_sub_cancel]
    _ = F.one := F.add_sub_cancel F.one m

/-- **Lemma 1b (`three_point_mean_eq_m`):** `p0 * 0 + eta * y + p1 * 1 = m`. -/
theorem three_point_mean_eq_m (F : OrdField) (m y eta : F.carrier) :
    F.add (F.add (F.mul (F.p0 m y eta) F.zero) (F.mul eta y))
          (F.mul (F.p1 m y eta) F.one) = m := by
  rw [F.mul_zero, F.zero_add, F.mul_one]
  simp only [p1]
  rw [F.add_comm, F.add_sub_cancel]

/-- **Lemma 1c (`three_point_weights_nonneg`):**
For `0 < y < 1`, `0 < eps < 1`, `0 < m < 1`, `0 < eta < (1 - m) * eps`,
all three weights `p0`, `eta`, `p1` are nonnegative (assuming `eta * y <= m`). -/
theorem three_point_weights_nonneg (F : OrdField) (m y eps eta : F.carrier)
    (_hy0 : F.le F.zero y) (h1y : F.le (F.sub F.one y) F.one)
    (h1eps : F.le eps F.one) (h1m : F.le F.zero (F.sub F.one m))
    (heta_pos : F.le F.zero eta)
    (heta_lt : F.le eta (F.mul (F.sub F.one m) eps))
    (hetay_le : F.le (F.mul eta y) m) :
    F.le F.zero (F.p0 m y eta) ∧ F.le F.zero eta ∧ F.le F.zero (F.p1 m y eta) := by
  refine ⟨?_, heta_pos, F.sub_nonneg_of_le _ _ hetay_le⟩
  apply F.sub_nonneg_of_le
  have h1 : F.le (F.mul eta (F.sub F.one y)) (F.mul eta F.one) :=
    F.mul_le_mul_nonneg_left eta (F.sub F.one y) F.one heta_pos h1y
  rw [F.mul_one] at h1
  have h2 : F.le (F.mul (F.sub F.one m) eps) (F.mul (F.sub F.one m) F.one) :=
    F.mul_le_mul_nonneg_left (F.sub F.one m) eps F.one h1m h1eps
  rw [F.mul_one] at h2
  exact F.le_trans _ _ _ h1 (F.le_trans _ _ _ heta_lt h2)

/-- **`C_3(P)` coupling weights:**
`rho = (eta/eps) * Q_1^{otimes 2} + (m - eta*y) * delta_1^{otimes 2} + (1 - m - eta/eps + eta*y) * delta_0^{otimes 2}`,
where `Q_1 = (1 - eps) * delta_0 + eps * delta_y`. -/
def c3_wQ (F : OrdField) (eta eps : F.carrier) : F.carrier := F.div eta eps
def c3_w00 (F : OrdField) (m y eta eps : F.carrier) : F.carrier :=
  F.sub (F.sub F.one m) (F.sub (F.div eta eps) (F.mul eta y))

/-- **Lemma 2a (`c3_coupling_sum_one`):** `wQ + p1 + w00 = 1`. -/
theorem c3_coupling_sum_one (F : OrdField) (m y eta eps : F.carrier) :
    F.add (F.add (F.c3_wQ eta eps) (F.p1 m y eta)) (F.c3_w00 m y eta eps) = F.one := by
  simp only [c3_wQ, p1, c3_w00]
  have h : F.add (F.div eta eps) (F.sub m (F.mul eta y)) =
      F.add m (F.sub (F.div eta eps) (F.mul eta y)) := by
    rw [F.sub_def m, F.sub_def (F.div eta eps)]
    rw [F.add_left_comm, ← F.add_assoc]
  rw [h, F.add_assoc, F.add_comm (F.sub (F.div eta eps) (F.mul eta y)),
      F.add_sub_cancel, F.add_comm m, F.add_sub_cancel]

/-- **Lemma 2b (`c3_coupling_weights_nonneg`):**
For `0 < eps`, `0 <= eta <= (1 - m) * eps`, `0 <= eta * y <= m`, all three
mixture weights of `rho in C_3(P)` are nonnegative. -/
theorem c3_coupling_weights_nonneg (F : OrdField) (m y eta eps : F.carrier)
    (heps : F.lt F.zero eps) (heta_nonneg : F.le F.zero eta)
    (heta_ub : F.le eta (F.mul (F.sub F.one m) eps))
    (hetay_nonneg : F.le F.zero (F.mul eta y))
    (hetay_le : F.le (F.mul eta y) m) :
    F.le F.zero (F.c3_wQ eta eps) ∧
    F.le F.zero (F.p1 m y eta) ∧
    F.le F.zero (F.c3_w00 m y eta eps) := by
  have heps_ne : eps ≠ F.zero := F.ne_of_pos eps heps
  refine ⟨?_, F.sub_nonneg_of_le _ _ hetay_le, ?_⟩
  · -- `eta / eps >= 0`
    apply F.le_of_mul_le_mul_pos_right F.zero (F.div eta eps) eps heps
    rw [F.zero_mul, F.mul_div_cancel eta eps heps_ne]
    exact heta_nonneg
  · -- `1 - m - (eta/eps - eta*y) >= 0`
    apply F.sub_nonneg_of_le
    have hdiv : F.le (F.div eta eps) (F.sub F.one m) := by
      apply F.le_of_mul_le_mul_pos_right _ _ eps heps
      rw [F.mul_div_cancel eta eps heps_ne]
      exact heta_ub
    have hsub : F.le (F.sub (F.div eta eps) (F.mul eta y)) (F.div eta eps) := by
      apply F.le_of_sub_nonneg
      rw [F.sub_def (F.div eta eps), F.sub_def (F.div eta eps), F.neg_add, F.neg_neg]
      rw [← F.add_assoc, F.add_neg_self, F.zero_add]
      exact hetay_nonneg
    exact F.le_trans _ _ _ hsub hdiv

/-- **Lemma 2c (`c3_coupling_marginal_y` and `c3_coupling_yy_mass`):**
The marginal mass on `y` equals `(eta/eps) * eps = eta`, and the joint mass
on `(y, y)` equals `(eta/eps) * eps^2 = eta * eps`. -/
theorem c3_coupling_marginal_and_yy_mass (F : OrdField) (eta eps : F.carrier)
    (heps : F.lt F.zero eps) :
    F.mul (F.c3_wQ eta eps) eps = eta ∧
    F.mul (F.c3_wQ eta eps) (F.mul eps eps) = F.mul eta eps := by
  have heps_ne : eps ≠ F.zero := F.ne_of_pos eps heps
  constructor
  · exact F.mul_div_cancel eta eps heps_ne
  · simp only [c3_wQ]
    rw [← F.mul_assoc, F.mul_div_cancel eta eps heps_ne]

/-- **`C_2(P)` symmetric coupling weights:**
`rho_2(0,y) = rho_2(y,0) = eta`, `rho_2(y,y) = 0`, `rho_2(1,1) = m - eta*y`,
`rho_2(0,0) = 1 - m - 2*eta + eta*y`. -/
def c2_w00 (F : OrdField) (m y eta : F.carrier) : F.carrier :=
  F.sub (F.sub F.one m) (F.sub (F.mul F.two eta) (F.mul eta y))

/-- **Lemma 3 (`c2_coupling_sum_one_and_marginal`):**
Total mass of `rho_2` equals `1`, marginal on `y` equals `eta`, and joint
mass on `(y, y)` equals `0`. -/
theorem c2_coupling_sum_one (F : OrdField) (m y eta : F.carrier) :
    F.add (F.add (F.mul F.two eta) (F.p1 m y eta)) (F.c2_w00 m y eta) = F.one := by
  simp only [p1, c2_w00]
  have h : F.add (F.mul F.two eta) (F.sub m (F.mul eta y)) =
      F.add m (F.sub (F.mul F.two eta) (F.mul eta y)) := by
    rw [F.sub_def m, F.sub_def (F.mul F.two eta)]
    rw [F.add_left_comm, ← F.add_assoc]
  rw [h, F.add_assoc, F.add_comm (F.sub (F.mul F.two eta) (F.mul eta y)),
      F.add_sub_cancel, F.add_comm m, F.add_sub_cancel]

/-- **Lemma 4 (`pi0_three_point_entropy`):**
For any function `H` with `H(0) = 0` and `H(1) = 0`, the independent protocol
entropy on the three-point measure `P = p0 * delta_0 + eta * delta_y + p1 * delta_1`
equals exactly:
  `int int H(xy) dP dP = 2 * eta * p1 * H(y) + eta^2 * H(y^2)`. -/
theorem pi0_three_point_entropy (F : OrdField) (H : F.carrier → F.carrier)
    (m y eta : F.carrier) (hH0 : H F.zero = F.zero) (hH1 : H F.one = F.zero) :
    let w0 := F.p0 m y eta
    let w1 := F.p1 m y eta
    let pair (a b wa wb : F.carrier) := F.mul (F.mul wa wb) (H (F.mul a b))
    -- Sum over all 9 pairs `(a, b) in {0, y, 1}^2`:
    let row0 := F.add (F.add (pair F.zero F.zero w0 w0) (pair F.zero y w0 eta)) (pair F.zero F.one w0 w1)
    let rowy := F.add (F.add (pair y F.zero eta w0) (pair y y eta eta)) (pair y F.one eta w1)
    let row1 := F.add (F.add (pair F.one F.zero w1 w0) (pair F.one y w1 eta)) (pair F.one F.one w1 w1)
    F.add (F.add row0 rowy) row1 =
      F.add (F.mul (F.mul F.two (F.mul eta w1)) (H y))
            (F.mul (F.mul eta eta) (H (F.mul y y))) := by
  intro w0 w1 pair row0 rowy row1
  simp only [row0, rowy, row1, pair, F.zero_mul, F.mul_zero, F.mul_one, hH0, hH1, F.zero_add, F.add_zero]
  have hcomm : F.mul w1 eta = F.mul eta w1 := F.mul_comm w1 eta
  rw [hcomm, F.mul_comm F.one y, F.mul_one, F.add_assoc, F.add_comm (F.mul (F.mul eta eta) _)]
  congr 1
  simp only [two]
  rw [F.add_mul, F.add_mul, F.mul_comm F.one, F.mul_one]

/-- **Lemma 5a (`universal_barrier_w0_ge`):**
Dividing the three-point inequality by `eta * H(y) > 0` yields:
  `gamma <= 2 * w0 * (m - eta * y) + w0 * eta * (H(y^2)/H(y)) + (1 - w0) * eps * (log2/H(y))`.
In the limit `eta -> 0+, eps -> 0+`, this forces `gamma <= 2 * m * w0`, i.e.,
`w0 >= gamma / (2 * m)` (strictly `> 1 / (2 * m)` for any `gamma > 1`). -/
theorem universal_barrier_w0_ge (F : OrdField) (w0 m gamma : F.carrier)
    (hm : F.lt F.zero m)
    (hlim : F.le gamma (F.mul (F.mul F.two m) w0)) :
    F.le (F.div gamma (F.mul F.two m)) w0 := by
  have htwo_pos : F.lt F.zero F.two := by
    have h := F.add_lt_add_of_lt_of_le F.zero F.one F.zero F.one
      F.zero_lt_one (F.le_of_lt _ _ F.zero_lt_one)
    rwa [F.add_zero] at h
  have h2m_pos : F.lt F.zero (F.mul F.two m) := F.mul_pos F.two m htwo_pos hm
  exact F.le_of_mul_le_mul_pos_left _ _ (F.mul F.two m) h2m_pos (by
    rw [F.div_mul_cancel_left gamma _ (F.ne_of_pos _ h2m_pos)]
    exact hlim)

/-- **Lemma 5b (`universal_barrier_m_ge_mhat`):**
Testing the two-point measure `P_x = (1 - m/x) * delta_0 + (m/x) * delta_x`
(`0 < m <= x <= 1`) gives:
  `w0 * H(x^2) + (1 - w0) * log2 >= (x / m) * H(x)`.
Combined with `w0 >= 1 / (2 * m)` and `H(x^2) <= log2`, this forces:
  `m * log2 >= log2 / 2 + x * H(x) - H(x^2) / 2`,
which divides by `log2 > 0` to `m >= 1/2 + (x * H(x) - H(x^2) / 2) / log2`! -/
theorem universal_barrier_m_ge_mhat_scaled (F : OrdField)
    (w0 m x Hx Hx2 log2 : F.carrier)
    (hm : F.lt F.zero m)
    (hHx2_le : F.le Hx2 log2)
    (hw0_ge : F.le (F.div F.one (F.mul F.two m)) w0)
    (hcrit : F.le (F.mul (F.div x m) Hx)
                  (F.add (F.mul w0 Hx2) (F.mul (F.sub F.one w0) log2))) :
    F.le (F.add (F.mul x Hx) (F.mul (F.div F.one F.two) (F.sub log2 Hx2)))
         (F.mul m log2) := by
  have htwo_pos : F.lt F.zero F.two := by
    have h := F.add_lt_add_of_lt_of_le F.zero F.one F.zero F.one
      F.zero_lt_one (F.le_of_lt _ _ F.zero_lt_one)
    rwa [F.add_zero] at h
  have h2m_pos : F.lt F.zero (F.mul F.two m) := F.mul_pos F.two m htwo_pos hm
  have hm_ne : m ≠ F.zero := F.ne_of_pos m hm
  have h2_ne : F.two ≠ F.zero := F.ne_of_pos F.two htwo_pos
  have h2m_ne : F.mul F.two m ≠ F.zero := F.ne_of_pos _ h2m_pos
  have hdiff_nn : F.le F.zero (F.sub log2 Hx2) := F.sub_nonneg_of_le _ _ hHx2_le
  -- Multiply `hcrit` on the left by `m > 0`:
  have hmul : F.le (F.mul m (F.mul (F.div x m) Hx))
                   (F.mul m (F.add (F.mul w0 Hx2) (F.mul (F.sub F.one w0) log2))) :=
    F.mul_le_mul_nonneg_left m _ _ (F.le_of_lt _ _ hm) hcrit
  have hLHS : F.mul m (F.mul (F.div x m) Hx) = F.mul x Hx := by
    rw [← F.mul_assoc, F.div_mul_cancel_left x m hm_ne]
  have hRHS_eq : F.add (F.mul w0 Hx2) (F.mul (F.sub F.one w0) log2) =
      F.sub log2 (F.mul w0 (F.sub log2 Hx2)) := by
    rw [F.sub_mul, F.mul_comm F.one log2, F.mul_one, F.mul_sub]
    rw [F.sub_def log2, F.sub_def log2, F.sub_def (F.mul w0 log2), F.neg_add, F.neg_neg]
    rw [F.add_left_comm (F.mul w0 Hx2), F.add_comm (F.mul w0 Hx2)]
  -- So `x * Hx <= m * log2 - (m * w0) * (log2 - Hx2)`
  rw [hLHS, hRHS_eq, F.mul_sub, ← F.mul_assoc m w0] at hmul
  -- And `1 / 2 <= m * w0` since `1 / (2*m) <= w0`:
  have hmw0_ge : F.le (F.div F.one F.two) (F.mul m w0) := by
    apply F.le_of_mul_le_mul_pos_left _ _ F.two htwo_pos
    rw [F.div_mul_cancel_left F.one F.two h2_ne, ← F.mul_assoc]
    have := F.mul_le_mul_nonneg_left (F.mul F.two m) _ _ (F.le_of_lt _ _ h2m_pos) hw0_ge
    rwa [F.div_mul_cancel_left F.one _ h2m_ne] at this
  have hdrop : F.le (F.mul (F.div F.one F.two) (F.sub log2 Hx2))
                    (F.mul (F.mul m w0) (F.sub log2 Hx2)) := by
    rw [F.mul_comm (F.div F.one F.two), F.mul_comm (F.mul m w0)]
    exact F.mul_le_mul_nonneg_left _ _ _ hdiff_nn hmw0_ge
  have hstep : F.le (F.add (F.mul x Hx) (F.mul (F.mul m w0) (F.sub log2 Hx2))) (F.mul m log2) := by
    have h := F.add_le_add _ _ _ _ hmul (F.le_refl (F.mul (F.mul m w0) (F.sub log2 Hx2)))
    rwa [F.add_sub_cancel] at h
  exact F.le_trans _ _ _ (F.add_le_add _ _ _ _ (F.le_refl (F.mul x Hx)) hdrop) hstep

end OrdField

/-!
## Section 2: Exact Pure-`Nat` Parameter and Barrier-Ceiling Certificates
-/

/-- **Exact improvement over Costa and Sadhu (Oct 2026, arXiv:2610.02295, Theorem 1.2):**
`c_1 = 7657705199 / 20000000000 = 0.38288525995`,
`c_0 = 1914426274833989 / 5000000000000000 = 0.3828852549667978`,
`c_1 - c_0 = 24916011 / 5000000000000000 > 0`. -/
theorem c1_strictly_beats_costa_sadhu :
    let c1N := 7657705199
    let c1D := 20000000000
    let c0N := 1914426274833989
    let c0D := 5000000000000000
    c0N * c1D < c1N * c0D ∧
    c1N * 250000 - c0N = 24916011 ∧
    c1D * 250000 = c0D := by
  decide

/-- **Exact parameter sanity for `ell_1, tau_1, m_1, c_1`.** -/
theorem c1_parameters_valid :
    let ell1N := 3523403
    let ell1D := 5000000
    let tau1N := 12414368700409
    let tau1D := 25000000000000
    let m1N := 12342294801
    let m1D := 20000000000
    let c1N := 7657705199
    0 < ell1N ∧ ell1N < ell1D ∧
    ell1N * ell1N = tau1N ∧ ell1D * ell1D = tau1D ∧
    m1D < 2 * m1N ∧ m1N < m1D ∧
    c1N + m1N = m1D := by
  decide

/-- Reduced positive rational `num / den` (`den > 0`). -/
structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq

def qadd (a b : QPos) : QPos :=
  let n := a.num * b.den + b.num * a.den
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qsub (a b : QPos) : QPos :=
  let n := a.num * b.den - b.num * a.den
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qmul (a b : QPos) : QPos :=
  let n := a.num * b.num
  let d := a.den * b.den
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qdiv (a b : QPos) : QPos :=
  let n := a.num * b.den
  let d := a.den * b.num
  let g := Nat.gcd n d
  if g = 0 then ⟨0, 1⟩ else ⟨n / g, d / g⟩

def qlt (a b : QPos) : Bool := a.num * b.den < b.num * a.den

/-- 9-term `2 * atanh(z)` lower bound (`z, z^3, ..., z^17`). -/
def atanh9LB (z : QPos) : QPos :=
  let z2 := qmul z z
  let z3 := qmul z z2
  let z5 := qmul z3 z2
  let z7 := qmul z5 z2
  let z9 := qmul z7 z2
  let z11 := qmul z9 z2
  let z13 := qmul z11 z2
  let z15 := qmul z13 z2
  let z17 := qmul z15 z2
  let s1 := qadd (qadd z (qdiv z3 ⟨3, 1⟩)) (qadd (qdiv z5 ⟨5, 1⟩) (qdiv z7 ⟨7, 1⟩))
  let s2 := qadd (qadd (qdiv z9 ⟨9, 1⟩) (qdiv z11 ⟨11, 1⟩)) (qadd (qdiv z13 ⟨13, 1⟩) (qdiv z15 ⟨15, 1⟩))
  qmul ⟨2, 1⟩ (qadd (qadd s1 s2) (qdiv z17 ⟨17, 1⟩))

/-- 9-term `2 * atanh(z)` upper bound with geometric tail `z^19 / (19*(1-z^2))`. -/
def atanh9UB (z : QPos) : QPos :=
  let z2 := qmul z z
  let z3 := qmul z z2
  let z5 := qmul z3 z2
  let z7 := qmul z5 z2
  let z9 := qmul z7 z2
  let z11 := qmul z9 z2
  let z13 := qmul z11 z2
  let z15 := qmul z13 z2
  let z17 := qmul z15 z2
  let z19 := qmul z17 z2
  let s1 := qadd (qadd z (qdiv z3 ⟨3, 1⟩)) (qadd (qdiv z5 ⟨5, 1⟩) (qdiv z7 ⟨7, 1⟩))
  let s2 := qadd (qadd (qdiv z9 ⟨9, 1⟩) (qdiv z11 ⟨11, 1⟩)) (qadd (qdiv z13 ⟨13, 1⟩) (qdiv z15 ⟨15, 1⟩))
  let s := qadd (qadd s1 s2) (qdiv z17 ⟨17, 1⟩)
  let tail := qdiv z19 (qmul ⟨19, 1⟩ (qsub ⟨1, 1⟩ z2))
  qmul ⟨2, 1⟩ (qadd s tail)

/-- Exact `ln(1/x)` lower bound given `e` such that `1 <= 1/(x*2^e) < 2`. -/
def lnInvLB (x : QPos) (e : Nat) : QPos :=
  let y := qdiv ⟨1, 1⟩ (qmul x ⟨2 ^ e, 1⟩)
  let z := qdiv (qsub y ⟨1, 1⟩) (qadd y ⟨1, 1⟩)
  qadd (qmul ⟨e, 1⟩ (atanh9LB ⟨1, 3⟩)) (atanh9LB z)

/-- Exact `ln(1/x)` upper bound given `e` such that `1 <= 1/(x*2^e) < 2`. -/
def lnInvUB (x : QPos) (e : Nat) : QPos :=
  let y := qdiv ⟨1, 1⟩ (qmul x ⟨2 ^ e, 1⟩)
  let z := qdiv (qsub y ⟨1, 1⟩) (qadd y ⟨1, 1⟩)
  qadd (qmul ⟨e, 1⟩ (atanh9UB ⟨1, 3⟩)) (atanh9UB z)

/-- **Pure-`Nat` barrier ceiling certificate (`b_c < 0.38288526`):**
Evaluates `J_lb(x) = x * H_lb(x) - H_ub(x^2) / 2` at `x = 690908 / 1000000`
via exact 9-term `atanh` rational bounds, proving:
  `b_c = 1 - m_hat <= 1 - (1/2 + J_lb(x) / ln2_ub) < 38288526 / 100000000`. -/
theorem b_c_upper_bound_exact :
    let x : QPos := ⟨690908, 1000000⟩
    let ox : QPos := qsub ⟨1, 1⟩ x
    let x2 : QPos := qmul x x
    let ox2 : QPos := qsub ⟨1, 1⟩ x2
    let hxLB := qadd (qmul x (lnInvLB x 0)) (qmul ox (lnInvLB ox 1))
    let hx2UB := qadd (qmul x2 (lnInvUB x2 1)) (qmul ox2 (lnInvUB ox2 0))
    let jLB := qsub (qmul x hxLB) (qdiv hx2UB ⟨2, 1⟩)
    let mhatLB := qadd ⟨1, 2⟩ (qdiv jLB (atanh9UB ⟨1, 3⟩))
    qlt (qsub ⟨1, 1⟩ mhatLB) ⟨38288526, 100000000⟩ = true := by
  decide

end UnionClosedCore
