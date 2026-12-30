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
    5. Concrete finite-history proof from the four transition probabilities,
       with arbitrary (possibly different) adaptive marginal policies, and
       an equality case at one fair bit.

  Author: @staccoverflow
  No imports. Kernel-checked with -DautoImplicit=false.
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
  rw [R.mul_comm R.one a, R.mul_one, R.mul_comm R.one, R.mul_one]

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

/-!
## Sequential Π₅ from its transition probabilities

Here the one-step estimate and the decompositions in the abstract induction
are derived from finite sums. We keep the factor 4 on the covariance so the
entire argument works in the same ordered ring, including at zero variance.

### One bit
-/

def InUnit (x : R.carrier) : Prop := R.le R.zero x ∧ R.le x R.one

def bitVar (x : R.carrier) := R.mul x (R.sub R.one x)

def tilt (ell x : R.carrier) := R.mul ell (R.bitVar x)

def bitMean (x : R.carrier) (f : Bool → R.carrier) :=
  R.add (R.mul x (f false)) (R.mul (R.sub R.one x) (f true))

/-- Conditional variance of a one-bit observable. -/
def noise (x : R.carrier) (f : Bool → R.carrier) :=
  R.mul (R.bitVar x) (R.sq (R.sub (f false) (f true)))

/-- Signed shift of the mean under the positive tilt. -/
def response (ell x : R.carrier) (f : Bool → R.carrier) :=
  R.mul (R.tilt ell x) (R.sub (f false) (f true))

/-- Liu's Example 5, with false denoting zero. Starting from independence, add
    d to both diagonal cells and subtract d off diagonal, where d = tilt(x) tilt(y). -/
def kernel (ell x y : R.carrier) (u v : Bool) : R.carrier :=
  let d := R.mul (R.tilt ell x) (R.tilt ell y)
  match u, v with
  | false, false => R.add (R.mul x y) d
  | false, true  => R.sub (R.mul x (R.sub R.one y)) d
  | true, false  => R.sub (R.mul (R.sub R.one x) y) d
  | true, true   => R.add (R.mul (R.sub R.one x) (R.sub R.one y)) d

/-- Conditional expectation under the four transition probabilities. -/
def bitPair (ell x y : R.carrier) (f : Bool → Bool → R.carrier) :=
  let term := fun u v => R.mul (R.kernel ell x y u v) (f u v)
  R.add (R.add (term false false) (term false true))
        (R.add (term true false) (term true true))

theorem shuffle (a b c d : R.carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c, R.mul_comm b c, R.mul_assoc c b, ← R.mul_assoc]

theorem sq_mul (a b : R.carrier) : R.sq (R.mul a b) = R.mul (R.sq a) (R.sq b) :=
  R.shuffle a b a b

theorem noise_nonneg {x : R.carrier} (hx : R.InUnit x) (f : Bool → R.carrier) :
    R.le R.zero (R.noise x f) :=
  R.mul_nonneg _ _ (R.mul_nonneg _ _ hx.1 (R.sub_nonneg_of_le hx.2)) (R.sq_nonneg _)

/-- Multiply the one-bit variance bound by the variance of the observable.
    Scaling by two avoids division even when a bit is deterministic. -/
theorem response_bound (ell : R.carrier) {x : R.carrier} (hx : R.InUnit x)
    (f : Bool → R.carrier) :
    R.le (R.sq (R.mul R.two (R.response ell x f))) (R.mul (R.sq ell) (R.noise x f)) := by
  have h := R.mul_le_mul_of_nonneg_right (R.noise_nonneg hx f) (R.pi5_corr_bound ell x)
  unfold response tilt
  rw [R.sq_mul, R.sq_mul, R.sq_mul, R.mul_assoc (R.sq ell)]
  unfold noise bitVar four at h
  rw [R.mul_assoc (R.mul R.two R.two), R.mul_assoc (R.sq ell),
      ← R.mul_assoc (R.mul x _) (R.mul x _)] at h
  exact h

/-- The two conditional responses give the scaled HGR bound for one prefix pair. -/
theorem response_pair_bound (ell : R.carrier) {x y : R.carrier}
    (hx : R.InUnit x) (hy : R.InUnit y) (f g : Bool → R.carrier) :
    R.le (R.sq (R.mul R.four (R.mul (R.response ell x f) (R.response ell y g))))
      (R.mul (R.sq (R.sq ell)) (R.mul (R.noise x f) (R.noise y g))) := by
  have h := R.mul_le_mul_nonneg (R.sq_nonneg _)
    (R.mul_nonneg _ _ (R.sq_nonneg ell) (R.noise_nonneg hy g))
    (R.response_bound ell hx f) (R.response_bound ell hy g)
  rw [R.shuffle (R.sq ell)] at h
  unfold four
  rw [R.shuffle, R.sq_mul]
  exact h

private theorem add_pairs (a b c d : R.carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c, R.add_comm b c, R.add_assoc c b, ← R.add_assoc]

private theorem sub_mul_add_neg (a b c : R.carrier) :
    R.mul (R.sub a b) c = R.add (R.mul a c) (R.neg (R.mul b c)) := by
  rw [R.sub_eq, R.right_distrib, R.neg_mul]

/-- The four conditional outcomes give a product of means plus the response product. -/
theorem bitPair_product (ell x y : R.carrier) (f g : Bool → R.carrier) :
    R.bitPair ell x y (fun i j => R.mul (f i) (g j)) =
      R.add (R.mul (R.bitMean x f) (R.bitMean y g))
            (R.mul (R.response ell x f) (R.response ell y g)) := by
  dsimp only [bitPair, kernel]
  rw [R.right_distrib, R.sub_mul_add_neg (R.mul x _), R.sub_mul_add_neg (R.mul _ y),
      R.right_distrib]
  rw [R.add_pairs (R.mul _ _) (R.mul _ _),
      R.add_pairs (R.mul _ _) (R.neg _), R.add_pairs]
  refine congr (congrArg R.add ?_) ?_
  · unfold bitMean
    rw [R.right_distrib, R.left_distrib, R.left_distrib,
        R.shuffle x y, R.shuffle x (R.sub R.one y),
        R.shuffle (R.sub R.one x) y, R.shuffle (R.sub R.one x) (R.sub R.one y)]
  · unfold response
    rw [R.shuffle (R.tilt ell x) _ (R.tilt ell y), R.sub_eq (f false), R.sub_eq (g false)]
    conv =>
      rhs
      simp only [R.right_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_neg]

/-- The conditional second moment splits exactly, including at deterministic bits. -/
theorem bitMean_sq (x : R.carrier) (f : Bool → R.carrier) :
    R.bitMean x (fun i => R.sq (f i)) = R.add (R.sq (R.bitMean x f)) (R.noise x f) := by
  let y := R.sub R.one x
  have h : R.add x y = R.one := by
    unfold y
    rw [R.sub_eq, R.add_comm R.one, ← R.add_assoc, R.add_neg, R.zero_add]
  have hx : R.add (R.sq x) (R.mul x y) = x := by
    rw [sq, ← R.left_distrib, h, R.mul_one]
  have hy : R.add (R.sq y) (R.mul x y) = y := by
    rw [sq, R.mul_comm x y, ← R.left_distrib, R.add_comm y x, h, R.mul_one]
  unfold bitMean noise bitVar
  rw [R.sq_add_eq, R.sq_mul, R.sq_mul, R.shuffle x (f false),
      R.sq_sub_eq (f false) (f true),
      R.sub_eq (R.add _ _), R.left_distrib, R.mul_neg, ← R.mul_assoc (R.mul x y) R.two,
      R.mul_comm (R.mul x y) R.two, R.mul_assoc R.two, R.add_pairs,
      R.add_neg, R.add_zero, R.left_distrib, R.add_pairs,
      ← R.right_distrib, ← R.right_distrib, hx, hy]

private theorem tilt_range {ell x : R.carrier} (he : R.InUnit ell) (hx : R.InUnit x) :
    R.le R.zero (R.tilt ell x) ∧ R.le (R.tilt ell x) x ∧ R.le (R.tilt ell x) (R.sub R.one x) := by
  have hc := R.sub_nonneg_of_le hx.2
  have hcx : R.le (R.sub R.one x) R.one := by
    have h := R.add_le_add_left (R.sub R.one x) _ _ hx.1
    rwa [R.add_zero, R.sub_eq, R.add_assoc, R.add_comm (R.neg x), R.add_neg, R.add_zero, ← R.sub_eq] at h
  have hv := R.mul_nonneg _ _ hx.1 hc
  have ht := R.mul_le_mul_of_nonneg_right hv he.2
  rw [R.mul_comm R.one, R.mul_one] at ht
  refine ⟨R.mul_nonneg _ _ he.1 hv, R.le_trans _ _ _ ht ?_, R.le_trans _ _ _ ht ?_⟩
  · have h := R.mul_le_mul_of_nonneg_left hx.1 hcx
    rwa [R.mul_one] at h
  · have h := R.mul_le_mul_of_nonneg_right hc hx.2
    rwa [R.mul_comm R.one, R.mul_one] at h

/-- All four transition probabilities are nonnegative, including at deterministic nodes. -/
theorem kernel_nonneg {ell x y : R.carrier} (he : R.InUnit ell) (hx : R.InUnit x)
    (hy : R.InUnit y) (i j : Bool) : R.le R.zero (R.kernel ell x y i j) := by
  obtain ⟨ha, hax, hac⟩ := R.tilt_range he hx
  obtain ⟨hb, hby, hbc⟩ := R.tilt_range he hy
  have hxc := R.sub_nonneg_of_le hx.2
  have hyc := R.sub_nonneg_of_le hy.2
  cases i <;> cases j
  · exact R.add_nonneg (R.mul_nonneg _ _ hx.1 hy.1) (R.mul_nonneg _ _ ha hb)
  · exact R.sub_nonneg_of_le (R.mul_le_mul_nonneg ha hyc hax hbc)
  · exact R.sub_nonneg_of_le (R.mul_le_mul_nonneg ha hy.1 hac hby)
  · exact R.add_nonneg (R.mul_nonneg _ _ hxc hyc) (R.mul_nonneg _ _ ha hb)

private theorem bitPair_add (ell x y : R.carrier) (f g : Bool → Bool → R.carrier) :
    R.bitPair ell x y (fun i j => R.add (f i j) (g i j)) =
    R.add (R.bitPair ell x y f) (R.bitPair ell x y g) := by
  unfold bitPair
  dsimp only
  simp only [R.left_distrib]
  rw [R.add_pairs (R.mul _ (f false false)) (R.mul _ (g false false)),
      R.add_pairs (R.mul _ (f true false)) (R.mul _ (g true false)), R.add_pairs]

/-! ### Joint and marginal expectations on finite histories -/

/-- A length-indexed history. The last coordinate is the right component. -/
def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bits n × Bool

/-- Conditional probabilities of a zero, indexed by a side's own past. -/
abbrev Policy := (n : Nat) → Bits n → {x : R.carrier // R.InUnit x}

/-- Marginal expectation by successive conditioning on the last bit. -/
def mean (X : R.Policy) : (n : Nat) → (Bits n → R.carrier) → R.carrier
  | 0, f => f ()
  | n + 1, f => mean X n (fun a => R.bitMean (X n a).val (fun i => f (a, i)))

/-- The joint law starts with the empty pair and uses the four cells of Π₅ at each step. -/
def joint (ell : R.carrier) (X Y : R.Policy) :
    (n : Nat) → (Bits n → Bits n → R.carrier) → R.carrier
  | 0, f => f () ()
  | n + 1, f => joint ell X Y n (fun a b =>
      R.bitPair ell (X n a).val (Y n b).val (fun i j => f (a, i) (b, j)))

private theorem joint_congr (ell : R.carrier) (X Y : R.Policy) (n : Nat)
    {f g : Bits n → Bits n → R.carrier} (h : ∀ a b, f a b = g a b) :
    R.joint ell X Y n f = R.joint ell X Y n g := by
  induction n with
  | zero => exact h () ()
  | succ n ih =>
    rw [joint, joint]
    apply ih
    intro a b
    simp only [bitPair]
    erw [h, h, h, h]

private theorem joint_add (ell : R.carrier) (X Y : R.Policy) (n : Nat)
    (f g : Bits n → Bits n → R.carrier) :
    R.joint ell X Y n (fun a b => R.add (f a b) (g a b)) =
    R.add (R.joint ell X Y n f) (R.joint ell X Y n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [joint, joint, joint, ← ih]
    apply R.joint_congr
    intro a b
    exact R.bitPair_add ell _ _ (fun i j => f (a, i) (b, j)) (fun i j => g (a, i) (b, j))

private theorem bitMean_one (x : R.carrier) :
    R.bitMean x (fun _ => R.one) = R.one := by
  unfold bitMean
  rw [R.mul_one, R.mul_one, R.sub_eq, R.add_comm R.one, ← R.add_assoc, R.add_neg, R.zero_add]

private theorem response_one (ell x : R.carrier) :
    R.response ell x (fun _ => R.one) = R.zero := by
  unfold response
  rw [R.sub_self, R.mul_zero]

private theorem bitPair_congr (ell x y : R.carrier) {f g : Bool → Bool → R.carrier}
    (h : ∀ i j, f i j = g i j) : R.bitPair ell x y f = R.bitPair ell x y g := by
  dsimp only [bitPair]
  rw [h, h, h, h]

/-- Left marginal for every observable. -/
theorem joint_left (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f : Bits n → R.carrier) :
    R.joint ell X Y n (fun a _ => f a) = R.mean X n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [joint, mean, ← ih]
    apply R.joint_congr
    intro a b
    have h := R.bitPair_product ell (X n a).val (Y n b).val
      (fun i => f (a, i)) (fun _ => R.one)
    rw [R.bitMean_one, R.response_one, R.mul_one, R.mul_zero, R.add_zero] at h
    exact Eq.trans (R.bitPair_congr _ _ _ (fun _ _ => (R.mul_one _).symm)) h

/-- Right marginal for every observable. -/
theorem joint_right (ell : R.carrier) (X Y : R.Policy) (n : Nat) (g : Bits n → R.carrier) :
    R.joint ell X Y n (fun _ b => g b) = R.mean Y n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [joint, mean, ← ih]
    apply R.joint_congr
    intro a b
    have h := R.bitPair_product ell (X n a).val (Y n b).val
      (fun _ => R.one) (fun j => g (b, j))
    rw [R.bitMean_one, R.response_one, R.mul_comm R.one, R.mul_one, R.zero_mul,
        R.add_zero] at h
    refine Eq.trans (R.bitPair_congr _ _ _ ?_) h
    intro i j
    rw [R.mul_comm R.one, R.mul_one]

-- Lift marginal identities to a joint law with a dummy second coordinate.
private theorem mean_congr (X : R.Policy) (n : Nat) {f g : Bits n → R.carrier}
    (h : ∀ a, f a = g a) : R.mean X n f = R.mean X n g := by
  rw [← R.joint_left R.zero X X n f, ← R.joint_left R.zero X X n g]
  exact R.joint_congr _ _ _ _ (fun a _ => h a)

private theorem mean_add (X : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
    R.mean X n (fun a => R.add (f a) (g a)) = R.add (R.mean X n f) (R.mean X n g) := by
  rw [← R.joint_left R.zero X X n f, ← R.joint_left R.zero X X n g,
      ← R.joint_add, R.joint_left]

/-- The total joint mass is one at every depth. -/
theorem joint_one (ell : R.carrier) (X Y : R.Policy) (n : Nat) :
    R.joint ell X Y n (fun _ _ => R.one) = R.one := by
  rw [R.joint_left ell X Y n (fun _ => R.one)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean]
    exact Eq.trans (R.mean_congr X n (g := fun _ => R.one) (fun a =>
      R.bitMean_one (X n a).val)) ih

/-- Every nonnegative observable has nonnegative joint expectation. -/
theorem joint_nonneg {ell : R.carrier} (he : R.InUnit ell) (X Y : R.Policy)
    (n : Nat) (f : Bits n → Bits n → R.carrier) (hf : ∀ a b, R.le R.zero (f a b)) :
    R.le R.zero (R.joint ell X Y n f) := by
  induction n with
  | zero => exact hf () ()
  | succ n ih =>
    rw [joint]
    apply ih
    intro a b
    have cell := fun i j => R.mul_nonneg _ _
      (R.kernel_nonneg he (X n a).property (Y n b).property i j) (hf (a, i) (b, j))
    exact R.add_nonneg (R.add_nonneg (cell false false) (cell false true))
      (R.add_nonneg (cell true false) (cell true true))

/-! ### Closure under weighted sums of prefix pairs -/

/-- A covariance and two nonnegative second moments satisfying the scaled bound. -/
private def Controls (ell c u v : R.carrier) : Prop :=
  R.le R.zero u ∧ R.le R.zero v ∧
  R.le (R.sq (R.mul R.four c)) (R.mul (R.sq (R.sq ell)) (R.mul u v))

private theorem controls_add {ell c u v d s t : R.carrier}
    (hc : R.Controls ell c u v) (hd : R.Controls ell d s t) :
    R.Controls ell (R.add c d) (R.add u s) (R.add v t) := by
  refine ⟨R.add_nonneg hc.1 hd.1, R.add_nonneg hc.2.1 hd.2.1, ?_⟩
  rw [R.left_distrib]
  exact R.hgr_step_sq hc.1 hc.2.1 hd.1 hd.2.1 hc.2.2 hd.2.2

private theorem controls_weight {ell c u v p : R.carrier}
    (hp : R.le R.zero p) (h : R.Controls ell c u v) :
    R.Controls ell (R.mul p c) (R.mul p u) (R.mul p v) := by
  refine ⟨R.mul_nonneg _ _ hp h.1, R.mul_nonneg _ _ hp h.2.1, ?_⟩
  have hw := R.mul_le_mul_of_nonneg_left (R.sq_nonneg p) h.2.2
  rw [← R.mul_assoc R.four, R.mul_comm R.four p, R.mul_assoc p, R.sq_mul,
      R.shuffle p u p v, ← R.mul_assoc (R.sq (R.sq ell)), R.mul_comm (R.sq (R.sq ell)),
      R.mul_assoc (R.mul p p)]
  exact hw

/-- Sum a pointwise estimate against the actual joint law of the prefixes. -/
private theorem joint_controls {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (c u v : Bits n → Bits n → R.carrier)
    (h : ∀ a b, R.Controls ell (c a b) (u a b) (v a b)) :
    R.Controls ell (R.joint ell X Y n c) (R.joint ell X Y n u) (R.joint ell X Y n v) := by
  induction n with
  | zero => exact h () ()
  | succ n ih =>
    rw [joint, joint, joint]
    apply ih
    intro a b
    have cell := fun i j => R.controls_weight
      (R.kernel_nonneg he (X n a).property (Y n b).property i j) (h (a, i) (b, j))
    exact R.controls_add (R.controls_add (cell false false) (cell false true))
      (R.controls_add (cell true false) (cell true true))

/-! ### Total covariance, total variance and the sequential bound -/

def variance (X : R.Policy) (n : Nat) (f : Bits n → R.carrier) :=
  R.sub (R.mean X n (fun a => R.sq (f a))) (R.sq (R.mean X n f))

def covariance (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :=
  R.sub (R.joint ell X Y n (fun a b => R.mul (f a) (g b)))
        (R.mul (R.mean X n f) (R.mean Y n g))

/-- Conditional mean given the first n bits. -/
def project (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) (a : Bits n) :=
  R.bitMean (X n a).val (fun i => f (a, i))

def residualVar (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) (a : Bits n) :=
  R.noise (X n a).val (fun i => f (a, i))

def residualCov (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f g : Bits (n+1) → R.carrier)
    (a b : Bits n) :=
  R.mul (R.response ell (X n a).val (fun i => f (a, i)))
        (R.response ell (Y n b).val (fun j => g (b, j)))

private theorem add_sub_swap (a b c : R.carrier) :
    R.sub (R.add a b) c = R.add (R.sub a c) b := by
  rw [R.sub_eq, R.sub_eq, R.add_assoc, R.add_comm b, ← R.add_assoc]

/-- Law of total variance for the concrete marginal recursion. -/
theorem variance_succ (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) :
    R.variance X (n+1) f =
      R.add (R.variance X n (R.project X n f)) (R.mean X n (R.residualVar X n f)) := by
  unfold variance
  rw [mean, mean, ← R.add_sub_swap, ← R.mean_add]
  apply congrArg (fun z => R.sub z (R.sq (R.mean X n (R.project X n f))))
  apply R.mean_congr
  intro a
  exact R.bitMean_sq (X n a).val (fun i => f (a, i))

/-- Law of total covariance with the response product computed from the four cells. -/
theorem covariance_succ (ell : R.carrier) (X Y : R.Policy) (n : Nat)
    (f g : Bits (n+1) → R.carrier) :
    R.covariance ell X Y (n+1) f g =
      R.add (R.covariance ell X Y n (R.project X n f) (R.project Y n g))
        (R.joint ell X Y n (R.residualCov ell X Y n f g)) := by
  unfold covariance
  rw [joint, mean, mean, ← R.add_sub_swap, ← R.joint_add]
  apply congrArg (fun z => R.sub z
    (R.mul (R.mean X n (R.project X n f)) (R.mean Y n (R.project Y n g))))
  apply R.joint_congr
  intro a b
  exact R.bitPair_product ell (X n a).val (Y n b).val
    (fun i => f (a, i)) (fun j => g (b, j))

private theorem residual_controls {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits (n+1) → R.carrier) :
    R.Controls ell (R.joint ell X Y n (R.residualCov ell X Y n f g))
      (R.mean X n (R.residualVar X n f)) (R.mean Y n (R.residualVar Y n g)) := by
  rw [← R.joint_left ell X Y n, ← R.joint_right ell X Y n]
  apply R.joint_controls he
  intro a b
  exact ⟨R.noise_nonneg (X n a).property (fun i => f (a, i)),
         R.noise_nonneg (Y n b).property (fun j => g (b, j)),
         R.response_pair_bound ell (X n a).property (Y n b).property
           (fun i => f (a, i)) (fun j => g (b, j))⟩

private theorem seq_controls {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
    R.Controls ell (R.covariance ell X Y n f g) (R.variance X n f) (R.variance Y n g) := by
  induction n with
  | zero =>
    unfold covariance variance
    rw [joint, mean, mean, mean, mean, R.sub_self, R.sub_self, R.sub_self]
    refine ⟨R.le_refl _, R.le_refl _, ?_⟩
    rw [R.mul_zero, sq, R.mul_zero, R.mul_zero]
    exact R.le_refl _
  | succ n ih =>
    rw [R.covariance_succ, R.variance_succ, R.variance_succ]
    exact R.controls_add (ih (R.project X n f) (R.project Y n g))
      (R.residual_controls he X Y n f g)

/-- Maximal correlation for sequential Π₅. Both sides may use different adaptive
    conditional probabilities. Over the reals this says
    Cov(f,g)² ≤ (ell²/4)² Var(f) Var(g), with no division by a variance. -/
theorem pi5_sequential_hgr {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
    R.le (R.sq (R.mul R.four (R.covariance ell X Y n f g)))
      (R.mul (R.sq (R.sq ell)) (R.mul (R.variance X n f) (R.variance Y n g))) :=
  (R.seq_controls he X Y n f g).2.2

private theorem neg_zero : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero
  rwa [R.zero_add] at h

/-- Second-moment form for centered observables. -/
theorem pi5_sequential_centered {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier)
    (hf : R.mean X n f = R.zero) (hg : R.mean Y n g = R.zero) :
    R.le (R.sq (R.mul R.four (R.joint ell X Y n (fun a b => R.mul (f a) (g b)))))
      (R.mul (R.sq (R.sq ell))
        (R.mul (R.mean X n (fun a => R.sq (f a))) (R.mean Y n (fun b => R.sq (g b))))) := by
  have h := R.pi5_sequential_hgr he X Y n f g
  simp only [covariance, variance, hf, hg, sq, R.mul_zero, R.sub_eq, R.neg_zero, R.add_zero] at h
  exact h

/-! ### Equality at a fair first bit -/

/-- Constant coin and sign observable used to witness sharpness. -/
def coin (x : R.carrier) (hx : R.InUnit x) : R.Policy := fun _ _ => ⟨x, hx⟩

def signBit : Bool → R.carrier
  | false => R.one
  | true => R.neg R.one

def firstSign (a : Bits 1) : R.carrier := R.signBit a.2

/-- A fair first bit attains the coefficient. In a ring with a half h,
    the sign has mean zero and variance one, and 4 times its covariance
    with the other side's sign is exactly ell². -/
theorem pi5_fair_sharp (ell h : R.carrier) (hh : R.InUnit h) (hf : R.add h h = R.one) :
    let X := R.coin h hh
    R.mean X 1 R.firstSign = R.zero ∧
    R.variance X 1 R.firstSign = R.one ∧
    R.mul R.four (R.covariance ell X X 1 R.firstSign R.firstSign) = R.sq ell := by
  intro X
  have hc : R.sub R.one h = h := by
    rw [← hf, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
  have hm : R.bitMean h R.signBit = R.zero := by
    dsimp only [bitMean, signBit]
    rw [hc, R.mul_neg, R.mul_one, R.add_neg]
  have hs : R.bitMean h (fun i => R.sq (R.signBit i)) = R.one := by
    dsimp only [bitMean, signBit, sq]
    rw [R.neg_mul, R.mul_neg R.one, R.neg_neg, R.mul_one, hc, R.mul_one, hf]
  have ht : R.mul R.two h = R.one := by
    unfold two
    rw [R.right_distrib, R.mul_comm R.one, R.mul_one, hf]
  have hr : R.mul R.two (R.response ell h R.signBit) = ell := by
    dsimp only [response, tilt, bitVar, signBit]
    rw [hc, R.sub_eq R.one, R.neg_neg]
    change R.mul R.two (R.mul (R.mul ell (R.mul h h)) R.two) = ell
    rw [← R.mul_assoc ell h, R.mul_assoc (R.mul ell h) h, R.mul_comm h R.two,
        ht, R.mul_one, ← R.mul_assoc, R.mul_comm R.two ell, R.mul_assoc, ht, R.mul_one]
  refine ⟨hm, ?_, ?_⟩
  · change R.sub (R.bitMean h (fun i => R.sq (R.signBit i))) (R.sq (R.bitMean h R.signBit)) = _
    rw [hs, hm, sq, R.mul_zero, R.sub_eq, R.neg_zero, R.add_zero]
  · change R.mul R.four (R.sub (R.bitPair ell h h (fun i j => R.mul (R.signBit i) (R.signBit j)))
      (R.mul (R.bitMean h R.signBit) (R.bitMean h R.signBit))) = _
    rw [R.bitPair_product, hm, R.mul_zero, R.zero_add, R.sub_eq, R.neg_zero, R.add_zero]
    unfold four
    rw [R.shuffle, hr]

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

#print axioms HGRInvariance.OrdRing.kernel_nonneg
#print axioms HGRInvariance.OrdRing.bitPair_product
#print axioms HGRInvariance.OrdRing.bitMean_sq
#print axioms HGRInvariance.OrdRing.response_pair_bound
#print axioms HGRInvariance.OrdRing.joint_left
#print axioms HGRInvariance.OrdRing.joint_right
#print axioms HGRInvariance.OrdRing.joint_one
#print axioms HGRInvariance.OrdRing.joint_nonneg
#print axioms HGRInvariance.OrdRing.variance_succ
#print axioms HGRInvariance.OrdRing.covariance_succ
#print axioms HGRInvariance.OrdRing.pi5_sequential_hgr
#print axioms HGRInvariance.OrdRing.pi5_sequential_centered
#print axioms HGRInvariance.OrdRing.pi5_fair_sharp

end HGRInvariance

/-! ### Sharpness survives arbitrary adaptive continuations -/

namespace HGRInvariance.OrdRing

variable (R : OrdRing)

private theorem bitMean_const (x z : R.carrier) :
    R.bitMean x (fun _ => z) = z := by
  unfold bitMean
  rw [← R.right_distrib, R.sub_eq, R.add_comm R.one, ← R.add_assoc, R.add_neg, R.zero_add,
      R.mul_comm, R.mul_one]

/-- Forgetting the last bit gives the previous marginal law. -/
theorem mean_drop (X : R.Policy) (n : Nat) (f : Bits n → R.carrier) :
    R.mean X (n+1) (fun a => f a.1) = R.mean X n f := by
  rw [mean]
  exact R.mean_congr X n (fun a => R.bitMean_const (X n a).val (f a))

/-- Forgetting the last pair of bits gives the previous joint law. -/
theorem joint_drop (ell : R.carrier) (X Y : R.Policy) (n : Nat)
    (f : Bits n → Bits n → R.carrier) :
    R.joint ell X Y (n+1) (fun a b => f a.1 b.1) = R.joint ell X Y n f := by
  rw [joint]
  apply R.joint_congr
  intro a b
  have h := R.bitPair_product ell (X n a).val (Y n b).val
    (fun _ => f a b) (fun _ => R.one)
  rw [R.bitMean_const, R.bitMean_one, R.response_one, R.mul_one, R.mul_zero, R.add_zero] at h
  exact h

/-- The first-bit sign on a history of length n+1. -/
def firstSignAt : (n : Nat) → Bits (n+1) → R.carrier
  | 0, a => R.firstSign a
  | n+1, a => firstSignAt n a.1

/-- The two policies need only be fair at the root. Later transitions may
    differ and may depend on their entire respective histories. -/
theorem pi5_fair_sharp_at (ell h : R.carrier) (hf : R.add h h = R.one)
    (X Y : R.Policy) (hx : (X 0 ()).val = h) (hy : (Y 0 ()).val = h) (n : Nat) :
    let f := R.firstSignAt n
    R.mean X (n+1) f = R.zero ∧ R.mean Y (n+1) f = R.zero ∧
    R.variance X (n+1) f = R.one ∧ R.variance Y (n+1) f = R.one ∧
    R.mul R.four (R.covariance ell X Y (n+1) f f) = R.sq ell := by
  induction n with
  | zero =>
    have hh : R.InUnit h := hx ▸ (X 0 ()).property
    obtain ⟨hm, hv, hc⟩ := R.pi5_fair_sharp ell h hh hf
    dsimp only [variance, covariance, mean, joint]
    rw [hx, hy]
    exact ⟨hm, hm, hv, hv, hc⟩
  | succ n ih =>
    dsimp only [variance, covariance, firstSignAt]
    rw [R.mean_drop X _ (R.firstSignAt n), R.mean_drop Y _ (R.firstSignAt n),
        R.mean_drop X _ (fun a => R.sq (R.firstSignAt n a)),
        R.mean_drop Y _ (fun a => R.sq (R.firstSignAt n a)),
        R.joint_drop ell X Y _ (fun a b => R.mul (R.firstSignAt n a) (R.firstSignAt n b))]
    exact ih

#print axioms HGRInvariance.OrdRing.bitMean_const
#print axioms HGRInvariance.OrdRing.mean_drop
#print axioms HGRInvariance.OrdRing.joint_drop
#print axioms HGRInvariance.OrdRing.pi5_fair_sharp_at

end HGRInvariance.OrdRing

/-! ### Concrete rational policies and correlation coefficients -/

namespace HGRInvariance

open OrdRing (Bits)

/-- Lean's rational arithmetic and order satisfy all the laws used above. -/
abbrev ratRing : OrdRing where
  carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := Neg.neg
  le := (· ≤ ·)
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_total := fun _ _ => Rat.le_total
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  add_zero := Rat.add_zero
  add_neg := Rat.add_neg_cancel
  sub_eq := Rat.sub_eq_add_neg
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  mul_one := Rat.mul_one
  mul_zero := Rat.mul_zero
  left_distrib := Rat.mul_add
  add_le_add_left := fun _ _ _ => Rat.add_le_add_left.mpr
  mul_nonneg := fun _ _ => Rat.mul_nonneg
  sq_nonneg := by
    intro a
    cases Rat.nonneg_total a with
    | inl h => exact Rat.mul_nonneg h h
    | inr h =>
      have hs := Rat.mul_nonneg h h
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hs
  sq_le_sq_of_nonneg := by
    intro a b ha hb hsq
    cases Rat.le_total (a := a) (b := b) with
    | inl h => exact h
    | inr h =>
      cases Rat.le_iff_lt_or_eq.mp ha with
      | inr h0 => exact h0 ▸ hb
      | inl hp =>
        exact Rat.le_of_mul_le_mul_left
          (Rat.le_trans hsq (Rat.mul_le_mul_of_nonneg_right h hb)) hp

/-- Cancellation of the common scale in the squared covariance bound. -/
private theorem rat_unscale (c v ell : Rat)
    (h : (4 * c) * (4 * c) ≤ ((ell * ell) * (ell * ell)) * v) :
    c ^ 2 ≤ (ell * ell / 4) ^ 2 * v := by
  apply Rat.le_of_mul_le_mul_left (c := 4 * 4) _ (by decide +kernel)
  have mul_sq (x : Rat) : (4 * x) * (4 * x) = 4 * 4 * (x ^ 2) := by
    rw [Rat.pow_succ, Rat.pow_one]
    exact ratRing.shuffle 4 x 4 x
  rw [← mul_sq, ← Rat.mul_assoc (4 * 4), ← mul_sq, Rat.mul_comm 4 (ell * ell / 4),
      Rat.div_mul_cancel (by decide +kernel)]
  exact h

/-- All rational parameters, policies, depths and observables, with the factor
    expressed in ordinary rational arithmetic. No variance is divided out. -/
theorem rat_pi5_sequential_hgr {ell : Rat} (he : 0 ≤ ell ∧ ell ≤ 1)
    (X Y : ratRing.Policy) (n : Nat) (f g : Bits n → Rat) :
    (ratRing.covariance ell X Y n f g) ^ 2 ≤ (ell * ell / 4) ^ 2 *
      (ratRing.variance X n f * ratRing.variance Y n g) := by
  have h := ratRing.pi5_sequential_hgr he X Y n f g
  rw [show ratRing.four = (4 : Rat) by decide +kernel] at h
  exact rat_unscale _ _ _ h

/-- Parameter used in the refined certificate. -/
def ell₂ : Rat := 704680613832631560200631723633756777416 / 1000000000000000000000000000000000000000

/-- Sharp rational HGR coefficient at ell₂. -/
def rho₂ : Rat :=
  124143691877883601545982611759275709228600877256291463938361697114178341909264 /
  1000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem ell₂_in_unit : 0 ≤ ell₂ ∧ ell₂ ≤ 1 := by decide +kernel

theorem ell₂_factor : ell₂ * ell₂ / 4 = rho₂ := by decide +kernel

theorem ell₂_sequential_hgr (X Y : ratRing.Policy) (n : Nat) (f g : Bits n → Rat) :
    (ratRing.covariance ell₂ X Y n f g) ^ 2 ≤ rho₂ ^ 2 *
      (ratRing.variance X n f * ratRing.variance Y n g) := by
  rw [← ell₂_factor]
  exact rat_pi5_sequential_hgr ell₂_in_unit X Y n f g

/-- Equality at every positive depth for policies fair at the first bit. -/
theorem ell₂_fair_sharp (X Y : ratRing.Policy)
    (hx : (X 0 ()).val = (1 / 2 : Rat)) (hy : (Y 0 ()).val = (1 / 2 : Rat)) (n : Nat) :
    let f := ratRing.firstSignAt n
    ratRing.mean X (n+1) f = 0 ∧ ratRing.mean Y (n+1) f = 0 ∧
    ratRing.variance X (n+1) f = 1 ∧ ratRing.variance Y (n+1) f = 1 ∧
    ratRing.covariance ell₂ X Y (n+1) f f = rho₂ := by
  intro f
  have hf : (1 / 2 : Rat) + 1 / 2 = 1 := by decide +kernel
  obtain ⟨ma, mb, va, vb, h⟩ :=
    ratRing.pi5_fair_sharp_at ell₂ (1 / 2 : Rat) hf X Y hx hy n
  refine ⟨ma, mb, va, vb, ?_⟩
  rw [show ratRing.four = (4 : Rat) by decide +kernel] at h
  change (4 : Rat) * ratRing.covariance ell₂ X Y (n+1) f f = ell₂ * ell₂ at h
  rw [← ell₂_factor, ← h, Rat.mul_comm 4, Rat.mul_div_cancel (by decide +kernel)]

/-- The exact least uniform bound on absolute covariance at each positive
    depth, among all pairs of rational policies and unit-variance observables. -/
theorem ell₂_optimal (n : Nat) (b : Rat) :
    (∀ (X Y : ratRing.Policy) (f g : Bits (n+1) → Rat),
      ratRing.variance X (n+1) f = 1 → ratRing.variance Y (n+1) g = 1 →
      Rat.abs (ratRing.covariance ell₂ X Y (n+1) f g) ≤ b) ↔ rho₂ ≤ b := by
  have hr : 0 ≤ rho₂ := by decide +kernel
  constructor
  · intro hub
    have hh : (0 : Rat) ≤ 1 / 2 ∧ (1 / 2 : Rat) ≤ 1 := by decide +kernel
    let X := ratRing.coin (1 / 2 : Rat) hh
    obtain ⟨_, _, va, vb, hc⟩ := ell₂_fair_sharp X X rfl rfl n
    have h := hub X X _ _ va vb
    rwa [hc, Rat.abs_of_nonneg hr] at h
  · intro hb X Y f g hx hy
    have h := ell₂_sequential_hgr X Y (n+1) f g
    rw [hx, hy, Rat.mul_one, Rat.mul_one, Rat.pow_succ, Rat.pow_one,
        Rat.pow_succ, Rat.pow_one] at h
    apply Rat.le_trans _ hb
    apply ratRing.sq_le_sq_of_nonneg _ _ Rat.abs_nonneg hr
    let c := ratRing.covariance ell₂ X Y (n+1) f g
    change Rat.abs c * Rat.abs c ≤ rho₂ * rho₂
    cases Rat.le_total (a := (0 : Rat)) (b := c) with
    | inl hc => rwa [Rat.abs_of_nonneg hc]
    | inr hc => rwa [Rat.abs_of_nonpos hc, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

#print axioms HGRInvariance.ratRing
#print axioms HGRInvariance.rat_unscale
#print axioms HGRInvariance.rat_pi5_sequential_hgr
#print axioms HGRInvariance.ell₂_in_unit
#print axioms HGRInvariance.ell₂_factor
#print axioms HGRInvariance.ell₂_sequential_hgr
#print axioms HGRInvariance.ell₂_fair_sharp
#print axioms HGRInvariance.ell₂_optimal

end HGRInvariance
