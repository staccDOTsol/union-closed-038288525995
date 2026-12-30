/-
  Integer certificates for the sharp product-entropy bound.
  See NEXT_STEP_RESULT_V2.md for the real-variable argument, including
  why the fifth derivative and log enclosures give the claimed bound.
  All calculations below reduce in the Lean kernel.
-/
namespace EntropyEndpoint

/-! ## Sign of the fifth derivative

Keep the positive and negative monomials separate. Evaluating both
parts at (1,1) bounds every coefficient before cancellation. -/

structure Parts where
  pos : Nat
  neg : Nat

instance {n : Nat} : OfNat Parts n where ofNat := ⟨n, 0⟩
instance : Add Parts where add a b := ⟨a.pos + b.pos, a.neg + b.neg⟩
instance : Neg Parts where neg a := ⟨a.neg, a.pos⟩
instance : Sub Parts where sub a b := a + (-b)
instance : Mul Parts where
  mul a b := ⟨a.pos * b.pos + a.neg * b.neg, a.pos * b.neg + a.neg * b.pos⟩

private def fourth (z : Parts) : Parts := (z*z)*(z*z)

/-- Numerator of the fifth derivative of C log C for quartic C,
    with p,q,r,s the first through fourth derivatives. -/
def fifthNum (c p q r s : Parts) : Parts :=
  (5*p*s + 10*q*r)*c*c*c - (10*p*p*r + 15*p*q*q)*c*c
    + 20*p*p*p*q*c - 6*fourth p*p

/-- x=y/(1+y), tau=u/(1+u). The coefficients of the cleared
    numerator for -(0.23 H(g) - 2J)⁽⁵⁾, scaled by 100. -/
def numerator (y u : Parts) : Parts :=
  let d := 1+y
  let h := 1+2*y
  let w := 1+u
  let a := y*y*(w*d*d+u)
  let b := w*h*d*d-u*y*y
  let p := 2*y*(w*d*d+u*(1-y))
  let q := 2*w*d*d+2*u*(1-4*y+y*y)
  let r := 12*u*(y-1)
  let s := 24*u
  let v := fifthNum a p q r s * fourth b + fifthNum b (-p) (-q) (-r) (-s) * fourth a
  23*d*fourth h*v - 100*w*(4*d*d*d*(1+fourth h)+12*fourth d)*fourth a*fourth b

def radix : Nat := 2^64

theorem no_carry :
    let z := numerator 1 1
    z.pos + z.neg < radix := by decide

/-- Compare individual digits from low to high. The base case also
    checks that no higher digits in either expansion were discarded. -/
def compareDigits : Nat → Nat → Nat → Bool
  | 0, a, b => a == 0 && b == 0
  | n+1, a, b => (b % radix < a % radix) && compareDigits n (a / radix) (b / radix)

def packed : Parts := numerator ⟨radix^10, 0⟩ ⟨radix, 0⟩

/- Degree in u at most 9. The low 50 slots vanish and each of the
    next 320 slots has a strictly positive coefficient. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem coefficient_signs :
    packed.pos % radix^50 = 0 ∧ packed.neg % radix^50 = 0 ∧
    compareDigits 320 (packed.pos / radix^50) (packed.neg / radix^50) = true := by
  decide

#print axioms no_carry
#print axioms coefficient_signs

/-! ## Isolating the unique critical point and the endpoint

For 1 ≤ n/d ≤ 2, log(n/d) = 2 atanh((n-d)/(n+d)).
Each of the first 64 terms is rounded down on a 10^60 scale.
The remaining tail is less than one unit on that scale. -/
def scale : Nat := 10^60

def logTerms (a b : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
      let k := 2*j + 1
      logTerms a b j + (2 * scale * a^k) / (k * b^k)

def lo (n d : Nat) : Nat := logTerms (n-d) (n+d) 64
def hi (n d : Nat) : Nat := lo n d + 65

theorem tail_bound : 2 * scale * 9 < 8 * 129 * 3^129 := by decide

def D : Nat := 10^45
def L : Nat := 690907738725407754557261116504642918380781234
def U : Nat := L + 1

theorem log_domains :
    0 < L ∧ L < U ∧ U < D ∧
    2*(D-L) ≤ D ∧ D ≤ 4*(D-U) ∧ D ≤ D+L ∧ D+U ≤ 2*D := by decide

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-- J'(L/D) > 0, using the lower and upper scaled log sums. -/
theorem left_sign :
    L * hi (D+L) D < (D-L) * (lo 2 1 + lo D (2*(D-L))) := by decide

/-- J'(U/D) < 0. -/
theorem right_sign :
    (D-U) * (hi 2 1 + hi D (2*(D-U))) < U * lo (D+U) D := by decide

/-- At the root X, 2J(X) = (1-X) log(1+X).
    Bracket (1-a)/2 for a = 2J(X)/log 2. -/
def E : Nat := 10^44
def lower : Nat := 38288525996679779655820455520290980187032023
def upper : Nat := lower + 1

theorem endpoint_enclosure :
    0 < lo 2 1 ∧ 2*upper < E ∧
    E * ((D-L) * hi (D+U) D) < (E - 2*lower) * (D * lo 2 1) ∧
    (E - 2*upper) * (D * hi 2 1) < E * ((D-U) * lo (D+L) D) ∧
    23*E < 100 * (E - 2*upper) := by decide

/-! ## Rational protocol at the certified decimal -/
def ellN : Nat := 704680613832631560200631723633756777416
def ellD : Nat := 10^39
def deltaDen : Nat := 10^40

/-- Enclose tau = (1/2-X²)/(X²(1-X)²) within 10^(-40) of ell₂².
    All subtractions in the fractions are nonnegative. -/
theorem tau_enclosure :
    let t := ellN^2
    let b := ellD^2
    let nlo := (D^2 - 2*U^2) * D^2
    let nhi := (D^2 - 2*L^2) * D^2
    let dlo := 2 * L^2 * (D-U)^2
    let dhi := 2 * U^2 * (D-L)^2
    2*U^2 < D^2 ∧ 0 < dlo ∧ 2*nhi < dlo ∧
    0 < t ∧ 2*t < b ∧ b < t*deltaDen ∧
    (t*deltaDen-b) * dhi < nlo * (b*deltaDen) ∧
    nhi * (b*deltaDen) < (t*deltaDen+b) * dlo := by decide

def cN : Nat := 3828852599667977965582045552029098018703
def cD : Nat := 10^40

/-- Strict slack in the concavity comparison
    (1-2c₂)(1-δ) > 1-2 b_c, including the uncertainty in b_c. -/
theorem perturbation_slack :
    1 < deltaDen ∧ 2*cN < cD ∧
    (E - 2*lower) * (cD * deltaDen) < (cD - 2*cN) * (deltaDen-1) * E := by decide

theorem strict_improvement :
    7657705199 * cD < cN * 20000000000 ∧
    cD = 20000000000 * (5 * 10^29) ∧
    cN - 7657705199 * (5 * 10^29) = 167977965582045552029098018703 ∧
    cN * E < lower * cD ∧ upper * cD < (cN+1) * E := by decide

#print axioms tail_bound
#print axioms log_domains
#print axioms left_sign
#print axioms right_sign
#print axioms endpoint_enclosure
#print axioms tau_enclosure
#print axioms perturbation_slack
#print axioms strict_improvement

end EntropyEndpoint

/-! ## Scalar bounds for the separate conditional resampling argument

These checks refer to the small-entropy proof and parameter shift in
NEXT_STEP_RESULT_V2.md. The table inequalities are checked separately. -/
namespace TwoStep

open EntropyEndpoint (scale lo hi)

def unit : Nat := 10^18
def shift : Nat := 994930761064
def cNum : Nat := 400000994930761064
def mNum : Nat := unit - cNum

theorem shifted_target :
    5*cNum = 2*unit + 5*shift ∧ 2*unit < 5*cNum ∧
    5*mNum + 5*shift = 3*unit ∧ 5999*unit < 10000*mNum ∧
    cNum + mNum = unit ∧
    EntropyEndpoint.upper * unit < cNum * EntropyEndpoint.E := by decide

/-- log(50)=5 log 2 + log(50/32), log(150)=7 log 2 + log(150/128). -/
theorem small_log_bounds :
    32 ≤ 50 ∧ 50 ≤ 2*32 ∧ 128 ≤ 150 ∧ 150 ≤ 2*128 ∧
    7*scale < 2*(5 * lo 2 1 + lo 50 32) ∧
    5 * hi 2 1 + hi 50 32 < 4*scale ∧
    5*scale < 7 * lo 2 1 + lo 150 128 ∧
    36 * hi 2 1 < 25*scale := by decide

/-- With m ≥ 5999/10000, e ≤ 1/5000, use successively b² ≤ e/m
    and b² ≤ e/(8m). Include the tangent bound and sqrt(e)/4. -/
theorem small_bootstrap :
    10000 * 50^2 < 5000 * 5999 ∧
    9 + 16*50 < 50^2 ∧
    10000 * 150^2 < 8 * 5000 * 5999 ∧
    1000^2 < 4^2 * 4^2 * 5000 := by decide

/-- Upper bound on (1-m)/(1+m), sign of the derivative in a,
    and sqrt(2m/11) - 0.004 > 0.326. -/
theorem small_minimizer :
    1000*(10000-5999) < 251*(10000+5999) ∧
    20*251*3 < 25*1000 ∧
    2*5999*1000^2 > 11*10000*(326+4)^2 := by decide

/-- The last scalar lower bound is increasing and exceeds 9/1000
    already at m=5999/10000. -/
theorem small_margin :
    20*326^2*33 < (12*33-25)*1000^2 ∧
    7009 * 10 * 33 * (10000+5999) * 1000^2 <
      (12*33-25) * 5999 * (10000+5999) * 1000^2 +
      10 * (9998-5999) * 326^2 * 33 * 10000 := by decide

theorem corner_log_tail : 2 * 10^30 * 9 < 8 * 65 * 3^65 := by decide

#print axioms shifted_target
#print axioms small_log_bounds
#print axioms small_bootstrap
#print axioms small_minimizer
#print axioms small_margin
#print axioms corner_log_tail

end TwoStep

/-! ## Finite rational bounds behind the log checks

For a common positive denominator q, t j represents q times the j-th
scaled series term exactly. Each finite sum admits this representation.
All bounds below hold for every such choice of q and every truncation
at least as long as the certified prefix. -/
namespace EntropyEndpoint

theorem restore {x y : Nat} (h : y ≤ x) : x - y + y = x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ _) h)
    | succ x =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

/-- The primitive division algorithm gives both sides of the floor estimate. -/
theorem floor_bounds (x y : Nat) (hy : 0 < y) :
    x/y*y ≤ x ∧ x < (x/y+1)*y := by
  have step (f v : Nat) (hv : v < f) :
      Nat.div.go y hy f v hv * y ≤ v ∧ v < (Nat.div.go y hy f v hv + 1) * y := by
    induction f, v, hv using Nat.div.go.induct y hy with
    | case1 v f hv h ih =>
      rw [Nat.div.go, dite_eq_left h, Nat.succ_mul, Nat.succ_mul]
      have low := Nat.add_le_add_right ih.1 y
      have high := Nat.add_lt_add_right ih.2 y
      rw [restore h] at low high
      exact ⟨low, high⟩
    | case2 v f hv h =>
      rw [Nat.div.go, dite_eq_right h, Nat.zero_mul, Nat.one_mul]
      exact ⟨Nat.zero_le _, Nat.lt_of_not_le h⟩
  change Nat.div x y * y ≤ x ∧ x < (Nat.div x y + 1) * y
  rw [Nat.div.eq_def, dite_eq_left hy]
  exact step _ x (Nat.lt_succ_self _)

#print axioms restore
#print axioms floor_bounds

theorem mul_assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

#print axioms mul_assoc

theorem mul_swap (x y z : Nat) : x*y*z = x*z*y := by
  rw [mul_assoc, Nat.mul_comm y, mul_assoc]

theorem mul_four (x y z w : Nat) : x*y*(z*w) = x*z*(y*w) := by
  rw [← mul_assoc, mul_swap x y z, mul_assoc]

#print axioms mul_swap
#print axioms mul_four
end EntropyEndpoint


namespace EntropyEndpoint

/-- Eventually every finite rational sum can be expressed exactly
    with a common denominator, even when its terms are unreduced. -/
theorem common_denominator (u v : Nat → Nat) (hv : ∀ j, 0 < v j) (n : Nat) :
    ∃ q : Nat, 0 < q ∧ ∃ t : Nat → Nat, ∀ j, j < n → t j * v j = q * u j := by
  induction n with
  | zero =>
    exact ⟨1, Nat.zero_lt_succ _, fun _ => 0, fun j hj =>
      False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    obtain ⟨q, hq, t, ht⟩ := ih
    refine ⟨q * v n, Nat.mul_pos hq (hv n),
      fun j => if j = n then q * u j else t j * v n, ?_⟩
    intro j hj
    change (if j = n then q * u j else t j * v n) * v j = _
    by_cases e : j = n
    · subst j
      rw [ite_eq_left (Eq.refl n), mul_swap]
    · rw [ite_eq_right e, mul_swap, ht j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e),
          mul_swap]

def partialSum (t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => partialSum t j + t j

def exactTerms (s a b q : Nat) (t : Nat → Nat) (n : Nat) : Prop :=
  ∀ j, j < n → t j * ((2*j+1) * b^(2*j+1)) = q * (2*s * a^(2*j+1))

theorem exactTerms_exist (s a b n : Nat) (hb : 0 < b) :
    ∃ q : Nat, 0 < q ∧ ∃ t, exactTerms s a b q t n :=
  common_denominator (fun j => 2*s * a^(2*j+1)) (fun j => (2*j+1) * b^(2*j+1))
    (fun _ => Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pow_pos hb)) n

private theorem floor_scaled {q t u v : Nat} (hv : 0 < v) (h : t*v = q*u) :
    q*(u/v) ≤ t ∧ t ≤ q*(u/v+1) := by
  obtain ⟨l, r⟩ := floor_bounds u v hv
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hv
    rw [h, mul_assoc]
    exact Nat.mul_le_mul_left q l
  · apply Nat.le_of_mul_le_mul_right _ hv
    rw [h, mul_assoc]
    exact Nat.mul_le_mul_left q (Nat.le_of_lt r)

def floors (s a b : Nat) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let k := 2*j + 1
    floors s a b j + 2*s * a^k / (k * b^k)

/-- At most one rounding unit is lost per term, for any scale. -/
theorem prefix_rounding {s a b q n : Nat} {t : Nat → Nat}
    (hb : 0 < b) (h : exactTerms s a b q t n) :
    q * floors s a b n ≤ partialSum t n ∧
    partialSum t n ≤ q * (floors s a b n + n) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨l, r⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨l', r'⟩ := floor_scaled
      (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pow_pos hb)) (h n (Nat.lt_succ_self n))
    rw [partialSum, floors]
    constructor
    · rw [Nat.mul_add]
      exact Nat.add_le_add l l'
    · rw [← Nat.add_assoc, Nat.add_right_comm _ _ n, Nat.add_assoc, Nat.mul_add]
      exact Nat.add_le_add r r'

#print axioms common_denominator
#print axioms exactTerms_exist
#print axioms floor_scaled
#print axioms prefix_rounding

private theorem product_power (a b k : Nat) : (a*b)^k = a^k * b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ, mul_four]

def weight (j : Nat) := (2*j+1) * 3^(2*j+1)

theorem single_bound {s a b q n : Nat} {t : Nat → Nat}
    (hb : 0 < b) (ha : 3*a ≤ b) (h : exactTerms s a b q t n)
    (j : Nat) (hj : j < n) : t j * weight j ≤ q*(2*s) := by
  let k := 2*j+1
  have p := Nat.pow_le_pow_left ha k
  rw [product_power] at p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=k) hb)
  change t j * (k * 3^k) * b^k ≤ q * (2*s) * b^k
  rw [← mul_assoc, mul_swap, mul_assoc (t j) k (b^k), h j hj,
      ← mul_assoc q (2*s), mul_assoc (q*(2*s)), Nat.mul_comm (a^k)]
  exact Nat.mul_le_mul_left _ p

#print axioms product_power
#print axioms single_bound

theorem weight_growth (j : Nat) : weight j * 9 ≤ weight (j+1) := by
  unfold weight
  rw [mul_assoc, Nat.mul_succ 2 j]
  let k := 2*j+1
  have eq : 3^(k+2) = 3^k*9 := by
    rw [Nat.pow_succ, Nat.pow_succ, mul_assoc]
  change k * (3^k * 9) ≤ (k+2) * 3^(k+2)
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

def segment (t : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => t j + segment t (j+1) r

theorem sum_split (t : Nat → Nat) (j r : Nat) :
    partialSum t (j+r) = partialSum t j + segment t j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ, ← Nat.succ_add, ih, partialSum, segment, Nat.add_assoc]

/-- A uniform bound on every finite tail. Each term admits the
    majorant 2*s*q / weight j, decreasing by at least a factor 9. -/
theorem geometric_tail {s a b q : Nat} {t : Nat → Nat}
    (hb : 0 < b) (ha : 3*a ≤ b) (j r : Nat)
    (h : exactTerms s a b q t (j+r)) :
    8 * (weight j * segment t j r) ≤ q * (2*s) * 9 := by
  induction r generalizing j with
  | zero =>
    rw [segment, Nat.mul_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | succ r ih =>
    have first := single_bound hb ha h j (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
    rw [Nat.mul_comm] at first
    rw [Nat.add_succ, ← Nat.succ_add] at h
    have tail := ih (j+1) h
    have g := Nat.mul_le_mul_left 8
      (Nat.mul_le_mul_right (segment t (j+1) r) (weight_growth j))
    have last := Nat.le_trans g tail
    rw [mul_swap (weight j) 9, ← mul_assoc 8] at last
    have small := Nat.le_of_mul_le_mul_right last (by decide)
    rw [segment, Nat.mul_add, Nat.mul_add, Nat.mul_comm 8 (weight j * t j)]
    exact Nat.add_le_add (Nat.mul_le_mul_right 8 first) small

#print axioms weight_growth
#print axioms sum_split
#print axioms geometric_tail

theorem tail_unit {s a b q : Nat} {t : Nat → Nat}
    (hb : 0 < b) (ha : 3*a ≤ b) (j r : Nat)
    (h : exactTerms s a b q t (j+r))
    (hcut : 2*s*9 < 8 * weight j) :
    segment t j r ≤ q := by
  have tail := geometric_tail hb ha j r h
  rw [← mul_assoc, mul_assoc q] at tail
  have bound := Nat.le_trans tail (Nat.mul_le_mul_left q (Nat.le_of_lt hcut))
  rw [Nat.mul_comm q] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.lt_of_le_of_lt (Nat.zero_le _) hcut)

theorem reduced_argument {n d : Nat} (hd : 0 < d) (low : d ≤ n) (high : n ≤ 2*d) :
    0 < n+d ∧ 3*(n-d) ≤ n+d := by
  have ld : n-d ≤ d := by
    apply Nat.le_of_not_lt
    intro h
    have lt := Nat.add_lt_add_right h d
    rw [restore low] at lt
    rw [Nat.succ_mul, Nat.one_mul] at high
    exact Nat.not_le_of_gt lt high
  constructor
  · exact Nat.lt_of_lt_of_le hd (Nat.le_add_left d n)
  · rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
    have hl := Nat.add_le_add_left ld (n-d)
    rw [restore low] at hl
    exact Nat.add_le_add hl ld

/-- Bound every exact longer partial sum, for any valid reduced argument. -/
theorem finite_enclosure {s n d q j r : Nat} {t : Nat → Nat}
    (hd : 0 < d) (low : d ≤ n) (high : n ≤ 2*d)
    (hcut : 2*s*9 < 8 * weight j)
    (h : exactTerms s (n-d) (n+d) q t (j+r)) :
    q * floors s (n-d) (n+d) j ≤ partialSum t (j+r) ∧
    partialSum t (j+r) ≤ q * (floors s (n-d) (n+d) j + (j+1)) := by
  obtain ⟨hb, ha⟩ := reduced_argument hd low high
  have hx : exactTerms s (n-d) (n+d) q t j :=
    fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))
  obtain ⟨l, u⟩ := prefix_rounding hb hx
  have g := tail_unit hb ha j r h hcut
  rw [sum_split, ← Nat.add_assoc _ j 1, Nat.mul_succ]
  exact ⟨Nat.le_trans l (Nat.le_add_right _ _), Nat.add_le_add u g⟩

/-- These are the same floor sums as used by the kernel checks. -/
theorem floors_eq (a b n : Nat) : floors scale a b n = logTerms a b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [floors, logTerms, ih]

theorem endpoint_log_series {n d q r : Nat} {t : Nat → Nat}
    (hd : 0 < d) (low : d ≤ n) (high : n ≤ 2*d)
    (h : exactTerms scale (n-d) (n+d) q t (64+r)) :
    q * lo n d ≤ partialSum t (64+r) ∧ partialSum t (64+r) ≤ q * hi n d := by
  have cut : 2*scale*9 < 8 * weight 64 := tail_bound
  have bounds := finite_enclosure hd low high cut h
  rw [floors_eq] at bounds
  exact bounds

theorem corner_log_series {n d q r : Nat} {t : Nat → Nat}
    (hd : 0 < d) (low : d ≤ n) (high : n ≤ 2*d)
    (h : exactTerms (10^30) (n-d) (n+d) q t (32+r)) :
    let f := floors (10^30) (n-d) (n+d) 32
    q * f ≤ partialSum t (32+r) ∧ partialSum t (32+r) ≤ q * (f+33) := by
  have cut : 2*10^30*9 < 8 * weight 32 := TwoStep.corner_log_tail
  exact finite_enclosure hd low high cut h

#print axioms tail_unit
#print axioms reduced_argument
#print axioms finite_enclosure
#print axioms floors_eq
#print axioms endpoint_log_series
#print axioms corner_log_series

end EntropyEndpoint


/-! ## Supporting planes and upward rounding

The verifier rounds a quotient up at a fixed scale, then rounds up at
each squaring. All the comparisons here are natural cross-products. -/
namespace PlaneCertificate

open EntropyEndpoint (mul_assoc mul_four)

def ceilDiv (x y : Nat) : Nat := (x + (y-1)) / y

/-- Rounding upward costs strictly less than one unit. -/
theorem ceil_bounds (x y : Nat) (hy : 0 < y) :
    x ≤ ceilDiv x y * y ∧ ceilDiv x y * y < x + y := by
  cases y with
  | zero => exact False.elim (Nat.lt_irrefl _ hy)
  | succ t =>
    have h := EntropyEndpoint.floor_bounds (x+t) (t+1) hy
    let q := ceilDiv x (t+1)
    have hu : x+t < (q+1)*(t+1) := h.2
    rw [Nat.succ_mul, ← Nat.add_assoc _ t 1, ← Nat.succ_eq_add_one, ← Nat.succ_add] at hu
    exact ⟨Nat.le_of_lt_succ (Nat.add_lt_add_iff_right.mp hu),
      Nat.lt_succ_of_le h.1⟩

def rounded (s a b : Nat) : Nat → Nat
  | 0 => ceilDiv (s*a) b
  | k+1 =>
    let q := rounded s a b k
    ceilDiv (q*q) s

private theorem powAdd (a n m : Nat) : a^(n+m) = a^n * a^m := by
  induction m with
  | zero => exact (Nat.mul_one _).symm
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.pow_succ a (n+m), ih, Nat.pow_succ, mul_assoc]

private theorem powDouble (a k : Nat) : a^(2^(k+1)) = a^(2^k)*a^(2^k) := by
  rw [Nat.pow_succ 2 k, Nat.mul_comm _ 2, Nat.two_mul, powAdd]

/-- One rounded squaring step preserves the scaled upper bound. -/
theorem square_step {s a b q : Nat} (hs : 0 < s) (h : s*a ≤ q*b) :
    s*(a*a) ≤ ceilDiv (q*q) s * (b*b) := by
  have hsq := Nat.mul_le_mul h h
  rw [mul_four, mul_four q] at hsq
  have hc := (ceil_bounds (q*q) s hs).1
  rw [Nat.mul_comm _ s] at hc
  have bound := Nat.le_trans hsq (Nat.mul_le_mul_right (b*b) hc)
  rw [mul_assoc s s, mul_assoc s (ceilDiv _ _)] at bound
  exact Nat.le_of_mul_le_mul_left bound hs

/-- For every iteration count, rounded/s dominates (a/b)^(2^k). -/
theorem rounded_upper (s a b k : Nat) (hs : 0 < s) (hb : 0 < b) :
    s*a^(2^k) ≤ rounded s a b k * b^(2^k) := by
  induction k with
  | zero =>
    change s*(1*a) ≤ ceilDiv (s*a) b * (1*b)
    rw [Nat.one_mul, Nat.one_mul]
    exact (ceil_bounds (s*a) b hb).1
  | succ k ih =>
    rw [powDouble, powDouble b]
    exact square_step hs ih

/-- Soundness of the integer plane test for the rational majorant.
    For a given class, u/v is the plane coefficient divided by ρᵢ³.
    The initial a/b is 1/(1-d/2^k) in the verifier. -/
theorem plane_transfer {s a b k u v : Nat} (hs : 0 < s) (hb : 0 < b)
    (pass : rounded s a b k * v ≤ s * u) :
    a^(2^k) * v ≤ u * b^(2^k) := by
  have h := Nat.mul_le_mul_right v (rounded_upper s a b k hs hb)
  rw [mul_assoc s, mul_assoc (rounded s a b k), Nat.mul_comm (b^(2^k)),
      ← mul_assoc (rounded s a b k)] at h
  apply Nat.le_of_mul_le_mul_left (c := s) _ hs
  rw [← mul_assoc s u]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ pass)

#print axioms ceil_bounds
#print axioms square_step
#print axioms rounded_upper
#print axioms plane_transfer


/-! ## Rational trial simplex

For positive trial ratios a/D, b/D, c/D, d/D, the plane construction
uses a common denominator F and four singleton weights aD³,…,dD³.
The remaining weight is strictly positive. -/

private theorem addMul (x y z : Nat) : (x+y)*z = x*z + y*z := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm z, Nat.mul_comm z]

private theorem extendTrial {D j m n x : Nat} (hD : 0 < D)
    (hm : 0 < m) (hn : 0 < n) (hx : D^(j+1)+m*D^j ≤ x) :
    D^(j+2)+(m+n)*D^(j+1) < x*(D+n) := by
  have h₁ := Nat.mul_le_mul_right D hx
  rw [addMul, mul_assoc m, ← Nat.pow_succ, ← Nat.pow_succ] at h₁
  have h₂ := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (Nat.mul_pos hm (Nat.pow_pos hD))) hx
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ hn
  rw [Nat.mul_comm _ n] at h₃
  rw [addMul, ← Nat.add_assoc, Nat.mul_add x]
  exact Nat.add_lt_add_of_le_of_lt h₁ h₃

def F (D a b c d : Nat) : Nat := (D+a)*(D+b)*(D+c)*(D+d)-D^4

theorem trial_simplex {D a b c d : Nat} (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    a*D^3+b*D^3+c*D^3+d*D^3 < F D a b c d := by
  have h₁ : D^(0+1)+a*D^0 ≤ D+a := by
    change 1*D+a*1 ≤ D+a
    rw [Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  have h₂ := extendTrial hD ha hb h₁
  have h₃ := extendTrial (j := 1) hD (Nat.add_pos_left ha b) hc (Nat.le_of_lt h₂)
  have h₄ := extendTrial (j := 2) hD (Nat.add_pos_left (Nat.add_pos_left ha b) c)
    hd (Nat.le_of_lt h₃)
  apply (Nat.add_lt_add_iff_right (k := D^4)).mp
  unfold F
  rw [EntropyEndpoint.restore (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h₄)),
      Nat.add_comm _ (D^4), ← addMul, ← addMul, ← addMul]
  exact h₄

#print axioms trial_simplex

end PlaneCertificate


/-! ## V3 resampling, including the limiting corner of the new table -/
namespace V3

open EntropyEndpoint (lo hi)
open TwoStep (unit)

def shift : Nat := 1110805350696172
def target : Nat := 2*unit/5 + shift

theorem improvement :
    target = 401110805350696172 ∧
    TwoStep.cNum + 1109810419935108 = target ∧
    1116 * TwoStep.shift < shift ∧
    598*unit < 1000*(unit-target) := by decide

/-- Constants for the tangent estimate and the improved 8/3 divergence bound. -/
theorem bootstrap :
    1000 * 50^2 < 5000 * 598 ∧
    1000 * 150^2 < 8 * 5000 * 598 ∧
    1000*(1000-598) < 252*(1000+598) ∧
    64*252 < 25*1000 ∧
    2*598*1000^2 > 11*1000*(325+4)^2 := by decide

/-- Slope test and margin > 0.006 at m = 0.598. -/
theorem small_margin :
    64*325^2*33 < 3*(12*33-25)*1000^2 ∧
    7006*33*3*1000^2*10*(10000+5980) <
      (12*33-25)*5980*3*1000^2*(10000+5980) +
      32*325^2*33*10000*(9998-5980) := by decide

#print axioms improvement
#print axioms bootstrap
#print axioms small_margin

namespace Corner

/- The limiting cell uses nodes 23, 24 and reference 63 (zero-based).
   These 64-term directional bounds independently check the Python
   witness, which uses 32 terms. All logs below are negated. -/
def M : Nat := 10000000000000000
def x : Nat := 4898706138800000
def y : Nat := 4621332871400000
def s : Nat := 7417825536032785
def a : Nat := 5701879856928301
def gp : Nat := 12254412744734058
def gn : Nat := 0
def kx : Nat := 33249155745367808
def lx : Nat := 0
def rx : Nat := 0
def ky : Nat := 30874532209022096
def ly : Nat := 0
def ry : Nat := 669906716968367

def valid (n d j : Nat) : Prop :=
  0 < d ∧ d ≤ 2^j*n ∧ 2^j*n ≤ 2*d ∧ hi (2^j*n) d ≤ j * lo 2 1

def low (n d j : Nat) : Nat := j*lo 2 1 - hi (2^j*n) d
def high (n d j : Nat) : Nat := j*hi 2 1 - lo (2^j*n) d

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem domains :
    x ≤ M ∧ y ≤ M ∧ s < M ∧ a < M ∧ 0 < kx+ky ∧
    2*lx ≤ 5*M ∧ 2*ly ≤ 5*M ∧
    valid x M 2 ∧
    valid (M-x) M 1 ∧
    valid y M 2 ∧
    valid (M-y) M 1 ∧
    valid (s*a) (M*M) 2 ∧
    valid (s*(M-a)) (M*M) 2 ∧
    valid (M-s) M 2 := by
  unfold valid
  decide

open EntropyEndpoint (scale)

def pos (f : Nat → Nat → Nat → Nat) : Nat :=
  (5*M/2 - ly + ry)*(x*(f x M 2) + (M-x)*(f (M-x) M 1)) +
  (5*M/2 - lx + rx)*(y*(f y M 2) + (M-y)*(f (M-y) M 1)) +
  (M*M-x*y)*gp*(scale/M) + (3*M/5)*scale*(kx+ky) +
  535000*(M*scale/10^6)*(lx+ly)

def neg (f : Nat → Nat → Nat → Nat) : Nat :=
  6*(x*(M-y)*f (s*a) (M*M) 2 +
    y*(M-x)*f (s*(M-a)) (M*M) 2 +
    (M-x)*(M-y)*f (M-s) M 2) +
  (M*M-x*y)*gn*(scale/M) + scale*(x*ky+y*kx) +
  560000*(M*scale/10^6)*(rx+ry)

def slope : Nat := M*scale*(kx+ky)

/-- The shifted gap is positive, but becomes negative one unit later. -/
theorem tight :
    neg high * unit + slope * shift < pos low * unit ∧
    pos high * unit < neg low * unit + slope * (shift+1) := by decide

#print axioms domains
#print axioms tight
end Corner

/-! ## Two-point obstruction for the V2/V3 local comparison only -/
namespace Obstruction

def D : Nat := 10^6
def X : Nat := 687917
def T : Nat := 657963
def cutoff : Nat := 401111177317494191
def P : Nat := unit - cutoff
def Q : Nat := X*(unit/D)
def A : Nat := P^2*(D^2-X^2)
def C : Nat := (Q-P)^2*D^2

open Corner (valid low high)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ranges :
    target < cutoff ∧ cutoff-target = 371966798019 ∧
    0 < P ∧ P < Q ∧ Q*D = X*unit ∧ 0 < A ∧ 0 < C ∧
    0 < T ∧ T < D ∧ D ≤ 2*T ∧ D+T ≤ 2*D ∧
    valid X D 1 ∧ valid (D-X) D 2 ∧
    valid (X^2) (D^2) 2 ∧ valid (D^2-X^2) (D^2) 1 := by
  unfold valid
  decide

def hxLo : Nat := X*low X D 1 + (D-X)*low (D-X) D 2
def hxxHi : Nat := X^2*high (X^2) (D^2) 2 + (D^2-X^2)*high (D^2-X^2) (D^2) 1
def wHi : Nat :=
  3*T*hi (2*T) D + (4*D+T)*hi 2 1 - 3*(D+T)*lo (D+T) D

/-- Clear denominators in the upper bound for the expected local score.
    This checks a negative score, not an upper bound on the Frankl constant. -/
theorem negative_score :
    0 < wHi ∧
    (6*P^2*hxxHi + 2*P*(Q-P)*D^2*hi 2 1)*(A+C)*D + A^2*wHi <
      7*P*Q*D*hxLo*(A+C)*D := by decide

#print axioms ranges
#print axioms negative_score
end Obstruction
end V3

/-! ## Dumitru, Hexagon 2612.04815v1, p. 5

Check just the implication from the thinning estimate for rational
frequencies a/b. The estimate itself is an explicit hypothesis. -/
namespace DumitruV1

open EntropyEndpoint (mul_assoc mul_swap restore)

def thinning (a b : Nat) : Prop :=
  ∀ n d : Nat, 0 < n → n ≤ d → 10000*n*a ≤ 4042*d*b →
    344*d ≤ 1388628*(d-n)

theorem exceeds_base {a b : Nat} (h : thinning a b) : 4042*b < 10000*a := by
  apply Nat.lt_of_not_le
  intro hle
  have bad := h 1 1 (by decide) (Nat.le_refl _) hle
  exact (by decide : ¬ (344*1 ≤ 1388628*(1-1))) bad

theorem unthin {n d : Nat} (hnd : n ≤ d)
    (h : 344*d ≤ 1388628*(d-n)) : 1388628*n ≤ 1388284*d := by
  have bound := Nat.add_le_add_right h (1388628*n)
  rw [← Nat.mul_add, restore hnd] at bound
  have split : 1388628*d = 344*d + 1388284*d := by
    rw [Nat.mul_comm, show 1388628 = 344 + 1388284 by decide,
        Nat.mul_add, Nat.mul_comm d 344, Nat.mul_comm d 1388284]
  rw [split] at bound
  have cancel (x y z : Nat) (hxy : z+x ≤ z+y) : x ≤ y := by
    induction z with
    | zero => rw [Nat.zero_add, Nat.zero_add] at hxy; exact hxy
    | succ z ih =>
      rw [Nat.succ_add, Nat.succ_add] at hxy
      exact ih (Nat.le_of_succ_le_succ hxy)
  exact cancel _ _ _ bound

theorem conditional_bound {a b : Nat} (hb : 0 < b) (h : thinning a b) :
    701604297*b ≤ 1735355000*a := by
  have dom := Nat.le_of_lt (exceeds_base h)
  have cross : 10000*(4042*b)*a ≤ 4042*(10000*a)*b := by
    rw [← mul_assoc, mul_swap (10000*4042) b a, ← mul_assoc 4042 10000, Nat.mul_comm 4042 10000]
    exact Nat.le_refl _
  have raw := unthin dom (h _ _ (Nat.mul_pos (by decide) hb) dom cross)
  rw [← mul_assoc, ← mul_assoc] at raw
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  rw [← mul_assoc, ← mul_assoc]
  exact raw

theorem decimal_comparison : 4043*1735355000 < 10000*701604297 := by decide

#print axioms exceeds_base
#print axioms unthin
#print axioms conditional_bound
#print axioms decimal_comparison
end DumitruV1
