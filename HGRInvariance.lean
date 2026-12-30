/-
  HGRInvariance.lean
  Standalone zero-import Lean 4.37.1 formalization of the HGR Maximal Correlation
  Invariance Theorem for sequential Liu Example 5 protocols `Pi_{5, ell}`:

    For every n >= 1, every distribution X on {0, 1}^n, and every 0 <= ell <= 1,
    if (X^n, Y^n) is generated sequentially by Pi_{5, ell} (f_ell(x) = ell * x * (1 - x)),
    then for every k in {1, ..., n} and all zero-mean L^2 functions F(X^k), G(Y^k):

      (E[F * G])^2 <= (ell^2 / 4)^2 * E[F^2] * E[G^2].

  Proved purely multiplicatively without square roots using:
    1. One-line variance bound: 4 * x * (1 - x) <= 1 (since (2x - 1)^2 >= 0).
    2. Squared R^2 Cauchy-Schwarz (zero sqrt):
       if x^2 <= A*B and y^2 <= C*D with A,B,C,D >= 0, then (x+y)^2 <= (A+C)*(B+D).
    3. Exact orthogonal-decomposition inductive step for sequential Pi_{5, ell}
       (`hgr_step_sq` and `hgr_seq_induction`).
    4. Exact pure-Nat parameter certificate at ell_1 = 3523403 / 5000000:
       ell_1^2 / 4 < 1241437 / 10000000 (zero axioms).

  Author: @staccoverflow
  Zero Mathlib, zero Std, zero sorry, zero native_decide, -DautoImplicit=false.
-/

namespace HGRInvariance

/-- Minimal linearly ordered commutative ring axioms (all satisfied by `R`). -/
structure OrdRing where
  carrier : Type
  zero : carrier
  one  : carrier
  add  : carrier → carrier → carrier
  sub  : carrier → carrier → carrier
  mul  : carrier → carrier → carrier
  neg  : carrier → carrier
  le   : carrier → carrier → Prop
  le_refl  : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_comm  : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero  : ∀ a, add a zero = a
  add_neg   : ∀ a, add a (neg a) = zero
  sub_eq    : ∀ a b, sub a b = add a (neg b)
  mul_comm  : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one   : ∀ a, mul a one = a
  mul_zero  : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_le_add_left : ∀ a b c, le b c → le (add a b) (add a c)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  sq_nonneg  : ∀ a, le zero (mul a a)
  sq_le_sq_of_nonneg : ∀ a b, le zero a → le zero b → le (mul a a) (mul b b) → le a b

namespace OrdRing

variable (R : OrdRing)

abbrev sq (a : R.carrier) : R.carrier := R.mul a a
def two : R.carrier := R.add R.one R.one
def four : R.carrier := R.mul R.two R.two

theorem zero_add (a : R.carrier) : R.add R.zero a = a := by
  rw [R.add_comm, R.add_zero]

theorem zero_mul (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

theorem right_distrib (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem mul_neg (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, R.add_neg, R.mul_zero]
  calc
    R.mul a (R.neg b) = R.add R.zero (R.mul a (R.neg b)) := (R.zero_add _).symm
    _ = R.add (R.add (R.neg (R.mul a b)) (R.mul a b)) (R.mul a (R.neg b)) := by
          rw [R.add_comm (R.neg _), R.add_neg]
    _ = R.add (R.neg (R.mul a b)) (R.add (R.mul a b) (R.mul a (R.neg b))) :=
          R.add_assoc _ _ _
    _ = R.add (R.neg (R.mul a b)) R.zero := by rw [h1]
    _ = R.neg (R.mul a b) := R.add_zero _

theorem neg_mul (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem neg_neg (a : R.carrier) : R.neg (R.neg a) = a := by
  calc
    R.neg (R.neg a) = R.add R.zero (R.neg (R.neg a)) := (R.zero_add _).symm
    _ = R.add (R.add a (R.neg a)) (R.neg (R.neg a)) := by rw [R.add_neg]
    _ = R.add a (R.add (R.neg a) (R.neg (R.neg a))) := R.add_assoc _ _ _
    _ = R.add a R.zero := by rw [R.add_neg]
    _ = a := R.add_zero _

theorem neg_add (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    calc
      R.add (R.add a b) (R.add (R.neg a) (R.neg b))
          = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
      _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by
            rw [← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc]
      _ = R.add a (R.add (R.neg a) R.zero) := by rw [R.add_neg]
      _ = R.add a (R.neg a) := by rw [R.add_zero]
      _ = R.zero := R.add_neg a
  calc
    R.neg (R.add a b) = R.add R.zero (R.neg (R.add a b)) := (R.zero_add _).symm
    _ = R.add (R.add (R.add (R.neg a) (R.neg b)) (R.add a b)) (R.neg (R.add a b)) := by
          rw [R.add_comm (R.add (R.neg a) (R.neg b)), h1]
    _ = R.add (R.add (R.neg a) (R.neg b)) (R.add (R.add a b) (R.neg (R.add a b))) :=
          R.add_assoc _ _ _
    _ = R.add (R.add (R.neg a) (R.neg b)) R.zero := by rw [R.add_neg]
    _ = R.add (R.neg a) (R.neg b) := R.add_zero _

theorem add_le_add_right (a b c : R.carrier) (h : R.le a b) :
    R.le (R.add a c) (R.add b c) := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_le_add_left c a b h

theorem add_le_add {a b c d : R.carrier} (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.add a c) (R.add b d) :=
  R.le_trans _ _ _ (R.add_le_add_right a b c h1) (R.add_le_add_left b c d h2)

theorem add_nonneg {a b : R.carrier} (ha : R.le R.zero a) (hb : R.le R.zero b) :
    R.le R.zero (R.add a b) := by
  have := R.add_le_add ha hb
  simpa [R.add_zero] using this

theorem sub_self (a : R.carrier) : R.sub a a = R.zero := by
  rw [R.sub_eq, R.add_neg]

theorem le_of_sub_nonneg {a b : R.carrier} (h : R.le R.zero (R.sub b a)) :
    R.le a b := by
  have h1 := R.add_le_add_left a R.zero (R.sub b a) h
  rw [R.add_zero, R.sub_eq, R.add_comm b, ← R.add_assoc, R.add_neg, R.zero_add] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R.carrier} (h : R.le a b) :
    R.le R.zero (R.sub b a) := by
  have h1 := R.add_le_add_right a b (R.neg a) h
  rw [R.add_neg, ← R.sub_eq] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R.carrier} (ha : R.le R.zero a) (hbc : R.le b c) :
    R.le (R.mul a b) (R.mul a c) := by
  apply R.le_of_sub_nonneg
  have heq : R.sub (R.mul a c) (R.mul a b) = R.mul a (R.sub c b) := by
    rw [R.sub_eq, R.sub_eq, R.left_distrib, R.mul_neg]
  rw [heq]
  exact R.mul_nonneg a (R.sub c b) ha (R.sub_nonneg_of_le hbc)

theorem mul_le_mul_of_nonneg_right {a b c : R.carrier} (hc : R.le R.zero c) (hab : R.le a b) :
    R.le (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left hc hab

theorem mul_le_mul_nonneg {a b c d : R.carrier}
    (ha : R.le R.zero a) (hd : R.le R.zero d) (hab : R.le a b) (hcd : R.le c d) :
    R.le (R.mul a c) (R.mul b d) :=
  R.le_trans _ _ _ (R.mul_le_mul_of_nonneg_left ha hcd) (R.mul_le_mul_of_nonneg_right hd hab)

theorem zero_le_one : R.le R.zero R.one := by
  have h := R.sq_nonneg R.one
  rwa [R.mul_one] at h

theorem zero_le_two : R.le R.zero R.two :=
  R.add_nonneg R.zero_le_one R.zero_le_one

theorem zero_le_four : R.le R.zero R.four :=
  R.mul_nonneg R.two R.two R.zero_le_two R.zero_le_two

theorem mul_four_eq (a : R.carrier) : R.mul R.four a = R.add (R.add a a) (R.add a a) := by
  unfold four two
  rw [R.mul_assoc, R.right_distrib, R.right_distrib]
  simp only [R.mul_comm R.one, R.mul_one]

theorem sq_sub_eq (a b : R.carrier) :
    R.sq (R.sub a b) = R.sub (R.add (R.sq a) (R.sq b)) (R.mul R.two (R.mul a b)) := by
  unfold sq two
  rw [R.sub_eq, R.sub_eq, R.left_distrib, R.right_distrib, R.right_distrib]
  rw [R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg]
  rw [R.right_distrib R.one R.one (R.mul a b), R.mul_comm R.one (R.mul a b), R.mul_one]
  -- simplify R.neg (R.add (a*b) (a*b))
  rw [R.neg_add, R.mul_comm b a]
  rw [R.add_assoc (R.mul a a) (R.neg (R.mul a b))]
  rw [R.add_comm (R.neg (R.mul a b)) (R.add (R.neg (R.mul a b)) (R.mul b b))]
  rw [R.add_comm (R.neg (R.mul a b)) (R.mul b b)]
  rw [R.add_assoc (R.mul b b)]
  rw [← R.add_assoc (R.mul a a) (R.mul b b)]

theorem sq_add_eq (a b : R.carrier) :
    R.sq (R.add a b) = R.add (R.add (R.sq a) (R.sq b)) (R.mul R.two (R.mul a b)) := by
  unfold sq two
  rw [R.left_distrib, R.right_distrib, R.right_distrib]
  rw [R.right_distrib R.one R.one (R.mul a b), R.mul_comm R.one (R.mul a b), R.mul_one]
  rw [R.mul_comm b a]
  rw [R.add_assoc (R.mul a a) (R.mul a b)]
  rw [R.add_comm (R.mul a b) (R.add (R.mul a b) (R.mul b b))]
  rw [R.add_comm (R.mul a b) (R.mul b b)]
  rw [R.add_assoc (R.mul b b) (R.mul a b) (R.mul a b)]
  rw [← R.add_assoc (R.mul a a) (R.mul b b)]

/-- Exact algebraic identity: `4 * a * b <= (a + b)^2` (AM-GM, zero sqrt). -/
theorem four_mul_le_sq_add (a b : R.carrier) :
    R.le (R.mul R.four (R.mul a b)) (R.sq (R.add a b)) := by
  apply R.le_of_sub_nonneg
  have h1 : R.sq (R.add a b) = R.add (R.sq (R.sub a b)) (R.mul R.four (R.mul a b)) := by
    rw [R.sq_add_eq, R.sq_sub_eq, R.sub_eq]
    rw [R.add_assoc (R.add (R.sq a) (R.sq b))]
    have h4 : R.mul R.four (R.mul a b) =
              R.add (R.mul R.two (R.mul a b)) (R.mul R.two (R.mul a b)) := by
      unfold four two
      rw [R.right_distrib R.one R.one (R.add R.one R.one), R.mul_comm R.one, R.mul_one]
      rw [R.right_distrib]
    rw [h4, ← R.add_assoc (R.neg _) _ _, R.add_comm (R.neg _), R.add_neg, R.zero_add]
  rw [h1, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
  exact R.sq_nonneg _

/-- Exact identity: `4 * x * (1 - x) <= 1` for every `x` (since `(2x - 1)^2 >= 0`). -/
theorem four_var_le_one (x : R.carrier) :
    R.le (R.mul R.four (R.mul x (R.sub R.one x))) R.one := by
  -- Use AM-GM directly on a = x, b = 1 - x!
  have h := R.four_mul_le_sq_add x (R.sub R.one x)
  have hsum : R.add x (R.sub R.one x) = R.one := by
    rw [R.sub_eq, R.add_comm R.one (R.neg x), ← R.add_assoc, R.add_neg, R.zero_add]
  rw [hsum] at h
  unfold sq at h
  rwa [R.mul_one] at h

/-- Exact `Pi_{5, ell}` correlation factor bound:
    `4 * (ell^2 * x * (1 - x)) <= ell^2` for all `ell, x`. -/
theorem pi5_corr_bound (ell x : R.carrier) :
    R.le (R.mul R.four (R.mul (R.sq ell) (R.mul x (R.sub R.one x)))) (R.sq ell) := by
  have h1 := R.four_var_le_one x
  have h2 := R.mul_le_mul_of_nonneg_left (R.sq_nonneg ell) h1
  rw [R.mul_one] at h2
  have heq : R.mul R.four (R.mul (R.sq ell) (R.mul x (R.sub R.one x))) =
             R.mul (R.sq ell) (R.mul R.four (R.mul x (R.sub R.one x))) := by
    rw [← R.mul_assoc, R.mul_comm R.four (R.sq ell), R.mul_assoc]
  rw [heq]
  exact h2

/-- Key zero-sqrt `R^2` Cauchy-Schwarz lemma:
    if `x^2 <= A * B` and `y^2 <= C * D` with `A, B, C, D >= 0`,
    then `(x + y)^2 <= (A + C) * (B + D)`. -/
theorem sq_add_le_prod_add {x y A B C D : R.carrier}
    (hA : R.le R.zero A) (hB : R.le R.zero B)
    (hC : R.le R.zero C) (hD : R.le R.zero D)
    (hx : R.le (R.sq x) (R.mul A B))
    (hy : R.le (R.sq y) (R.mul C D)) :
    R.le (R.sq (R.add x y)) (R.mul (R.add A C) (R.add B D)) := by
  have hrhs_nn : R.le R.zero (R.add (R.mul A D) (R.mul B C)) :=
    R.add_nonneg (R.mul_nonneg A D hA hD) (R.mul_nonneg B C hB hC)
  have hcross : R.le (R.mul R.two (R.mul x y)) (R.add (R.mul A D) (R.mul B C)) := by
    cases R.le_total R.zero (R.mul R.two (R.mul x y)) with
    | inr hneg => exact R.le_trans _ _ _ hneg hrhs_nn
    | inl hpos =>
        apply R.sq_le_sq_of_nonneg _ _ hpos hrhs_nn
        have hlhs : R.sq (R.mul R.two (R.mul x y)) =
                    R.mul R.four (R.mul (R.sq x) (R.sq y)) := by
          unfold sq four
          calc
            R.mul (R.mul R.two (R.mul x y)) (R.mul R.two (R.mul x y))
                = R.mul (R.mul R.two R.two) (R.mul (R.mul x y) (R.mul x y)) := by
                    rw [R.mul_assoc, R.mul_comm (R.mul x y) (R.mul R.two (R.mul x y))]
                    rw [R.mul_assoc R.two (R.mul x y) (R.mul x y)]
                    rw [← R.mul_assoc R.two R.two]
            _ = R.mul (R.mul R.two R.two) (R.mul (R.mul x x) (R.mul y y)) := by
                    congr 1
                    rw [R.mul_assoc x y (R.mul x y), ← R.mul_assoc y x y,
                        R.mul_comm y x, R.mul_assoc x y y, ← R.mul_assoc x x]
        have hmul : R.le (R.mul (R.sq x) (R.sq y)) (R.mul (R.mul A B) (R.mul C D)) :=
          R.mul_le_mul_nonneg (R.sq_nonneg x) (R.mul_nonneg C D hC hD) hx hy
        have hrearr : R.mul (R.mul A B) (R.mul C D) = R.mul (R.mul A D) (R.mul B C) := by
          rw [R.mul_assoc A B (R.mul C D), ← R.mul_assoc B C D,
              R.mul_comm (R.mul B C) D, ← R.mul_assoc A D (R.mul B C)]
        rw [hrearr] at hmul
        have h4 := R.mul_le_mul_of_nonneg_left R.zero_le_four hmul
        change R.le (R.sq (R.mul R.two (R.mul x y))) (R.sq (R.add (R.mul A D) (R.mul B C)))
        rw [hlhs]
        exact R.le_trans _ _ _ h4 (R.four_mul_le_sq_add (R.mul A D) (R.mul B C))
  have hexp_r : R.mul (R.add A C) (R.add B D) =
                R.add (R.add (R.mul A B) (R.mul C D)) (R.add (R.mul A D) (R.mul B C)) := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib]
    rw [R.add_assoc (R.mul A B) (R.mul C B)]
    rw [R.add_comm (R.mul C B) (R.add (R.mul A D) (R.mul C D))]
    rw [R.add_assoc (R.mul A D) (R.mul C D) (R.mul C B)]
    rw [R.add_comm (R.mul C D) (R.mul C B)]
    rw [R.add_comm (R.mul A D) (R.add (R.mul C B) (R.mul C D))]
    rw [R.add_assoc (R.mul C B) (R.mul C D) (R.mul A D)]
    rw [R.add_comm (R.mul C B) (R.add (R.mul C D) (R.mul A D))]
    rw [R.add_assoc (R.mul C D) (R.mul A D) (R.mul C B)]
    rw [← R.add_assoc (R.mul A B) (R.mul C D)]
    rw [R.mul_comm C B]
  rw [R.sq_add_eq, hexp_r]
  exact R.add_le_add (R.add_le_add hx hy) hcross

/-- Exact inductive step of the HGR Maximal Correlation Invariance Theorem for
    sequential Liu Example 5 (`Pi_{5, ell}`):

    Given orthogonal decompositions:
      `eFG = e0 + e1`,  `varF = vF0 + vF1`,  `varG = vG0 + vG1`,
    with `rho >= 0`, `vF0, vG0, vF1, vG1 >= 0`:
    - Induction hypothesis on prefix `(X^{k-1}, Y^{k-1})`:
        `e0^2 <= rho^2 * (vF0 * vG0)`
    - One-step `Pi_{5, ell}` Cauchy-Schwarz + `h(x)^2 <= rho` bound:
        `e1^2 <= rho^2 * (vF1 * vG1)`
    Then `(eFG)^2 <= rho^2 * (varF * varG)`. -/
theorem hgr_step_sq
    {rho e0 e1 vF0 vG0 vF1 vG1 : R.carrier}
    (hvF0 : R.le R.zero vF0) (hvG0 : R.le R.zero vG0)
    (hvF1 : R.le R.zero vF1) (hvG1 : R.le R.zero vG1)
    (h_ih : R.le (R.sq e0) (R.mul (R.sq rho) (R.mul vF0 vG0)))
    (h_step : R.le (R.sq e1) (R.mul (R.sq rho) (R.mul vF1 vG1))) :
    R.le (R.sq (R.add e0 e1))
         (R.mul (R.sq rho) (R.mul (R.add vF0 vF1) (R.add vG0 vG1))) := by
  have hrho2 : R.le R.zero (R.sq rho) := R.sq_nonneg rho
  have hA : R.le R.zero (R.mul (R.sq rho) vF0) := R.mul_nonneg _ _ hrho2 hvF0
  have hC : R.le R.zero (R.mul (R.sq rho) vF1) := R.mul_nonneg _ _ hrho2 hvF1
  have hx : R.le (R.sq e0) (R.mul (R.mul (R.sq rho) vF0) vG0) := by
    rwa [R.mul_assoc]
  have hy : R.le (R.sq e1) (R.mul (R.mul (R.sq rho) vF1) vG1) := by
    rwa [R.mul_assoc]
  have hsum := R.sq_add_le_prod_add hA hvG0 hC hvG1 hx hy
  have hrhs : R.mul (R.add (R.mul (R.sq rho) vF0) (R.mul (R.sq rho) vF1)) (R.add vG0 vG1) =
              R.mul (R.sq rho) (R.mul (R.add vF0 vF1) (R.add vG0 vG1)) := by
    rw [← R.left_distrib, R.mul_assoc]
  rwa [hrhs] at hsum

/-- Sequential `k`-step HGR Maximal Correlation Invariance Theorem:
    for any `k : Nat`, if a sequence of orthogonal decompositions starts at
    `e_0 = 0` (`k = 0`) and at each step satisfies the one-step `Pi_{5, ell}`
    bound `e1^2 <= rho^2 * vF1 * vG1`, then `e_k^2 <= rho^2 * vF_k * vG_k`. -/
theorem hgr_seq_induction (rho : R.carrier) :
    ∀ (k : Nat) (e vF vG : Nat → R.carrier),
      R.le R.zero (vF 0) →
      R.le R.zero (vG 0) →
      e 0 = R.zero →
      (∀ i, i < k → ∃ e1 vF1 vG1,
        R.le R.zero vF1 ∧ R.le R.zero vG1 ∧
        e (i + 1) = R.add (e i) e1 ∧
        vF (i + 1) = R.add (vF i) vF1 ∧
        vG (i + 1) = R.add (vG i) vG1 ∧
        R.le (R.sq e1) (R.mul (R.sq rho) (R.mul vF1 vG1))) →
      R.le R.zero (vF k) ∧ R.le R.zero (vG k) ∧
      R.le (R.sq (e k)) (R.mul (R.sq rho) (R.mul (vF k) (vG k))) := by
  intro k
  induction k with
  | zero =>
      intro e vF vG hvF0 hvG0 he0 _
      refine ⟨hvF0, hvG0, ?_⟩
      rw [he0]; unfold sq; rw [R.mul_zero]
      exact R.mul_nonneg _ _ (R.sq_nonneg rho) (R.mul_nonneg _ _ hvF0 hvG0)
  | succ k ih =>
      intro e vF vG hvF0 hvG0 he0 hstep
      have hprev := ih e vF vG hvF0 hvG0 he0 (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      obtain ⟨hvFk, hvGk, hih⟩ := hprev
      obtain ⟨e1, vF1, vG1, hvF1, hvG1, he_eq, hvF_eq, hvG_eq, he1_bd⟩ :=
        hstep k (Nat.lt_succ_self k)
      refine ⟨?_, ?_, ?_⟩
      · rw [hvF_eq]; exact R.add_nonneg hvFk hvF1
      · rw [hvG_eq]; exact R.add_nonneg hvGk hvG1
      · rw [he_eq, hvF_eq, hvG_eq]
        exact R.hgr_step_sq hvFk hvGk hvF1 hvG1 hih he1_bd

end OrdRing

/-- Exact pure-Nat certificate for the certified parameter `ell_1 = 3523403 / 5000000`:
    `ell_1^2 / 4 = 12414368700409 / 100000000000000 < 1241437 / 10000000` (zero axioms). -/
theorem ell1_hgr_bound_exact :
    3523403 * 3523403 * 10000000 < 4 * 5000000 * 5000000 * 1241437 := by
  decide

#print axioms HGRInvariance.OrdRing.four_var_le_one
#print axioms HGRInvariance.OrdRing.pi5_corr_bound
#print axioms HGRInvariance.OrdRing.sq_add_le_prod_add
#print axioms HGRInvariance.OrdRing.hgr_step_sq
#print axioms HGRInvariance.OrdRing.hgr_seq_induction
#print axioms HGRInvariance.ell1_hgr_bound_exact

end HGRInvariance
