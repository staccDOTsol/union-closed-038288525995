# Sharp sequential HGR bound in Lean 4

**Verified locally on 2026-12-30** against `c18b36763fc76bf1c4c03aa5a66ee7f5f14aebb9`. No external push.

[`pi5_sequential_hgr`](HGRInvariance.lean#L785) proves the following inequality for every finite depth, every pair of adaptive bit policies and all observables of their respective histories. Each policy specifies the probability of zero from its own prefix. The protocol uses a common `0 ≤ ℓ ≤ 1`.

$$
\bigl(4\,\operatorname{Cov}(F,G)\bigr)^2
\le \ell^4\,\operatorname{Var}(F)\operatorname{Var}(G).
$$

**The uniform correlation factor is sharp.** For two fair first bits, let each sign be +1 on zero and −1 on one. [`pi5_fair_sharp`](HGRInvariance.lean#L820) gives mean zero, variance one and `4 Cov = ℓ²`. Hence the real-valued coefficient `ℓ²/4` is attained already at depth one. At `ℓ₁ = 3523403/5000000` this is exactly `12414368700409/100000000000000 = 0.12414368700409`.

This advances the Lean proof. The repository's lower bound `c_UC ≥ 7657705199/20000000000 = 0.38288525995` and its stated protocol ceiling are unchanged.

## What Lean now derives

The older `hgr_seq_induction` took a sequence of variance and covariance decompositions and a one-step inequality as hypotheses. The new proof establishes those facts from the transitions and uses `hgr_step_sq` to combine them.

1. Write `v(x) = x(1−x)` and `d = ℓ² v(x) v(y)`. In bit order `00, 01, 10, 11` the joint masses are `xy+d`, `x(1−y)−d`, `(1−x)y−d` and `(1−x)(1−y)+d`. Lean proves nonnegativity, total mass one and both marginal identities for the recursive law.
2. At each pair of prefixes, the residual covariance is the product of `ℓ v(x) ΔF` and `ℓ v(y) ΔG`, where `ΔF = F(0)−F(1)` at the current prefix. The residual variances are `v(x) ΔF²` and `v(y) ΔG²`. The inequality `4v(x) ≤ 1` gives the conditional bound without division, even for deterministic bits.
3. The proof sums this estimate with the actual joint prefix weights. The laws of total variance and total covariance then combine it with the bound for the conditional means. [`pi5_sequential_centered`](HGRInvariance.lean#L796) gives the centered second-moment form.

The scalar operations and order laws are parameters of the repository's `OrdRing`. The formalization uses finite sums over length-indexed bit histories. A concrete real-number instance, conversion of an external probability measure to a policy, and the analytic reduction to a bound on `c_UC` are outside this theorem. In the separate, unchanged `UnionClosedCore.lean`, `universal_barrier_w0_ge` still takes `γ ≤ 2mw₀` as its `hlim` input.

## Exact statements

The declarations below are in `HGRInvariance.OrdRing` with `variable (R : OrdRing)`. The patch includes their proofs.

```lean
theorem pi5_sequential_hgr {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
    R.le (R.sq (R.mul R.four (R.covariance ell X Y n f g)))
      (R.mul (R.sq (R.sq ell)) (R.mul (R.variance X n f) (R.variance Y n g)))

theorem pi5_sequential_centered {ell : R.carrier} (he : R.InUnit ell)
    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier)
    (hf : R.mean X n f = R.zero) (hg : R.mean Y n g = R.zero) :
    R.le (R.sq (R.mul R.four (R.joint ell X Y n (fun a b => R.mul (f a) (g b)))))
      (R.mul (R.sq (R.sq ell))
        (R.mul (R.mean X n (fun a => R.sq (f a))) (R.mean Y n (fun b => R.sq (g b)))))

theorem pi5_fair_sharp (ell h : R.carrier) (hh : R.InUnit h) (hf : R.add h h = R.one) :
    let X := R.coin h hh
    R.mean X 1 R.firstSign = R.zero ∧
    R.variance X 1 R.firstSign = R.one ∧
    R.mul R.four (R.covariance ell X X 1 R.firstSign R.firstSign) = R.sq ell
```

## Verification

Lean `4.37.1`, `arm64-apple-darwin24.6.0`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Both files compiled with warnings treated as errors. All **90** theorem declarations, including private helpers, returned an empty axiom set. No `sorry`, `admit`, `native_decide` or new axiom declaration occurs in executable Lean code. Replacing a simplifier call with direct rewrites removed the older `mul_four_eq` dependency on `propext`.

| File | Public | Private | Empty axiom sets |
|---|---:|---:|---:|
| `HGRInvariance.lean` | 46 | 18 | 64/64 |
| `UnionClosedCore.lean` | 13 | 13 | 26/26 |

`HGRInvariance.lean` adds 35 theorems. Its verified SHA-256 is `dd4332fe91d49b9a60f37739823df021b7aa466320c36cf75557752c28ad77f1`. The original certificate ran with Python 3.9.6 and mpmath 1.3.0, exiting 0. Its last line was

```text
ALL CHECKS PASSED: c_UC >= 7657705199/20000000000 = 0.382885259950000
```

The Python rerun checks the existing numerical certificate separately from the new Lean proof. The original parameters and script are unchanged.

### Reproduce from the repository root

```sh
elan run leanprover/lean4:v4.37.1 lean -j2 -DautoImplicit=false -DwarningAsError=true HGRInvariance.lean
elan run leanprover/lean4:v4.37.1 lean -j2 -DautoImplicit=false -DwarningAsError=true UnionClosedCore.lean
/usr/bin/python3 -B certify_improved_bound.py
shasum -a 256 -c SHA256SUMS.txt
git diff --check
```

<details>
<summary>Reproduce the full axiom audit using the two standalone sources</summary>

The HGR file prints 19 checks directly. This additional pass appends the remaining queries in memory, including those for private declarations. It writes no build artifacts.

```sh
python3 - <<'PY'
from pathlib import Path
import re, subprocess
lean=['elan','run','leanprover/lean4:v4.37.1','lean','-j2','-DautoImplicit=false','-DwarningAsError=true']
for mod in ['UnionClosedCore','HGRInvariance']:
    p=Path(mod+'.lean')
    s=p.read_text()
    result=subprocess.run(lean+[str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    assert result.returncode==0,result.stdout
    code=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
    assert not re.search(r'\b(sorry|admit|native_decide|sorryAx|axiom|unsafe)\b',code)
    print(mod, 'file passed, no prohibited proof tokens',flush=True)
    names=[]
    stack=[]
    for line in code.splitlines():
        if line.startswith('namespace '): stack.append(line.split()[1])
        if line.startswith('end '): assert stack.pop()==line.split()[1]
        m=re.match(r'^(?:private )?theorem (\w+)',line)
        if m: names.append('.'.join(stack+[m[1]]))
    explicit=re.findall(r'^#print axioms (\S+)',s,flags=re.M)
    augmented=s+'\n'+''.join('#print axioms '+t+'\n' for t in names if t not in explicit)
    r=subprocess.run(lean+['--stdin'],input=augmented,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    assert r.returncode==0,r.stdout
    print(mod, 'theorems',len(names),'explicit checks',len(explicit),flush=True)
    print(r.stdout,end="")
    assert len(r.stdout.splitlines())==len(names)
    assert all(any(line.endswith(t+"' does not depend on any axioms") for line in r.stdout.splitlines()) for t in names)
    print(mod, 'all checked with zero dependencies',flush=True)
PY
```

</details>

<details>
<summary>Exact Lean output for all 90 axiom checks</summary>

```text
'HGRInvariance.OrdRing.four_var_le_one' does not depend on any axioms
'HGRInvariance.OrdRing.pi5_corr_bound' does not depend on any axioms
'HGRInvariance.OrdRing.sq_add_le_prod_add' does not depend on any axioms
'HGRInvariance.OrdRing.hgr_step_sq' does not depend on any axioms
'HGRInvariance.OrdRing.hgr_seq_induction' does not depend on any axioms
'HGRInvariance.ell1_hgr_bound_exact' does not depend on any axioms
'HGRInvariance.OrdRing.kernel_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.bitPair_product' does not depend on any axioms
'HGRInvariance.OrdRing.bitMean_sq' does not depend on any axioms
'HGRInvariance.OrdRing.response_pair_bound' does not depend on any axioms
'HGRInvariance.OrdRing.joint_left' does not depend on any axioms
'HGRInvariance.OrdRing.joint_right' does not depend on any axioms
'HGRInvariance.OrdRing.joint_one' does not depend on any axioms
'HGRInvariance.OrdRing.joint_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.variance_succ' does not depend on any axioms
'HGRInvariance.OrdRing.covariance_succ' does not depend on any axioms
'HGRInvariance.OrdRing.pi5_sequential_hgr' does not depend on any axioms
'HGRInvariance.OrdRing.pi5_sequential_centered' does not depend on any axioms
'HGRInvariance.OrdRing.pi5_fair_sharp' does not depend on any axioms
'HGRInvariance.OrdRing.zero_add' does not depend on any axioms
'HGRInvariance.OrdRing.zero_mul' does not depend on any axioms
'HGRInvariance.OrdRing.right_distrib' does not depend on any axioms
'HGRInvariance.OrdRing.mul_neg' does not depend on any axioms
'HGRInvariance.OrdRing.neg_mul' does not depend on any axioms
'HGRInvariance.OrdRing.neg_neg' does not depend on any axioms
'HGRInvariance.OrdRing.neg_add' does not depend on any axioms
'HGRInvariance.OrdRing.add_le_add_right' does not depend on any axioms
'HGRInvariance.OrdRing.add_le_add' does not depend on any axioms
'HGRInvariance.OrdRing.add_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.sub_self' does not depend on any axioms
'HGRInvariance.OrdRing.le_of_sub_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.sub_nonneg_of_le' does not depend on any axioms
'HGRInvariance.OrdRing.mul_le_mul_of_nonneg_left' does not depend on any axioms
'HGRInvariance.OrdRing.mul_le_mul_of_nonneg_right' does not depend on any axioms
'HGRInvariance.OrdRing.mul_le_mul_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.zero_le_one' does not depend on any axioms
'HGRInvariance.OrdRing.zero_le_two' does not depend on any axioms
'HGRInvariance.OrdRing.zero_le_four' does not depend on any axioms
'HGRInvariance.OrdRing.mul_four_eq' does not depend on any axioms
'HGRInvariance.OrdRing.sq_sub_eq' does not depend on any axioms
'HGRInvariance.OrdRing.sq_add_eq' does not depend on any axioms
'HGRInvariance.OrdRing.four_mul_le_sq_add' does not depend on any axioms
'HGRInvariance.OrdRing.shuffle' does not depend on any axioms
'HGRInvariance.OrdRing.sq_mul' does not depend on any axioms
'HGRInvariance.OrdRing.noise_nonneg' does not depend on any axioms
'HGRInvariance.OrdRing.response_bound' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.add_pairs' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.sub_mul_add_neg' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.tilt_range' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.bitPair_add' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.joint_congr' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.joint_add' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.bitMean_one' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.response_one' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.bitPair_congr' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.mean_congr' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.mean_add' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.controls_add' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.controls_weight' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.joint_controls' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.add_sub_swap' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.residual_controls' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.seq_controls' does not depend on any axioms
'_private._stdin.0.HGRInvariance.OrdRing.neg_zero' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.zero_add' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.add_mul' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.neg_mul' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.zero_mul' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.mul_sub' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.sub_mul' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.add_left_comm' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.sub_self' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.add_sub_cancel' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.mul_nonneg' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.add_nonneg' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.le_of_mul_le_mul_pos_left' does not depend on any axioms
'_private._stdin.0.UnionClosedCore.OrdField.div_mul_cancel_left' does not depend on any axioms
'UnionClosedCore.OrdField.three_point_sum_one' does not depend on any axioms
'UnionClosedCore.OrdField.three_point_mean_eq_m' does not depend on any axioms
'UnionClosedCore.OrdField.three_point_weights_nonneg' does not depend on any axioms
'UnionClosedCore.OrdField.c3_coupling_sum_one' does not depend on any axioms
'UnionClosedCore.OrdField.c3_coupling_weights_nonneg' does not depend on any axioms
'UnionClosedCore.OrdField.c3_coupling_marginal_and_yy_mass' does not depend on any axioms
'UnionClosedCore.OrdField.c2_coupling_sum_one' does not depend on any axioms
'UnionClosedCore.OrdField.pi0_three_point_entropy' does not depend on any axioms
'UnionClosedCore.OrdField.universal_barrier_w0_ge' does not depend on any axioms
'UnionClosedCore.OrdField.universal_barrier_m_ge_mhat_scaled' does not depend on any axioms
'UnionClosedCore.c1_strictly_beats_costa_sadhu' does not depend on any axioms
'UnionClosedCore.c1_parameters_valid' does not depend on any axioms
'UnionClosedCore.b_c_upper_bound_exact' does not depend on any axioms
```

</details>

## Local diff

The unified diff below covers every changed file relative to the base revision except this self-referential report. The checksum manifest retains its original eight-file scope. The patch was checked by applying it to copies of the base files and comparing the results byte for byte with the working tree.

```text
 CHANGELOG.md       |   4 +
 HGRInvariance.lean | 503 ++++++++++++++++++++++++++++++++++++++++++++++++++++-
 README.md          |   8 +-
 SHA256SUMS.txt     |   6 +-
 4 files changed, 512 insertions(+), 9 deletions(-)
```

<details>
<summary>Full patch against c18b36763fc76bf1c4c03aa5a66ee7f5f14aebb9</summary>

```diff
diff --git a/CHANGELOG.md b/CHANGELOG.md
index c76874530d7c166293b79b98f424578d7e22440c..31c8e14ecffaddee4267dba4c980972f9ac9ae7d 100644
--- a/CHANGELOG.md
+++ b/CHANGELOG.md
@@ -1,5 +1,9 @@
 # Changelog

+## 2026-12-30T21:02Z
+- Proved the sequential HGR inequality from the four transition probabilities in `HGRInvariance.lean`. A one-bit fair sign attains the coefficient `ℓ²/4`. The bound on `c_UC` is unchanged.
+- Replaced the simplifier in `mul_four_eq` with direct rewrites. Lean 4.37.1 reports zero axiom dependencies for every theorem in both Lean files (64 HGR and 26 core, including private helpers).
+
 ## 2026-12-30T01:17Z
 - Add standalone zero-import, zero-axiom Lean `4.37.1` formalization `HGRInvariance.lean` (`382L`, `17,592B`, SHA-256 `00c91527e36837500a510bb39dd9f5c5b1a9e21c10bbffd222c7aefc633db301`, `6/6` headline theorems zero axioms).
 - Changed files: `HGRInvariance.lean` (added), `README.md` (documented `HGRInvariance.lean`, compile command, and exact `OrdRing` scope note; preserved Line-1 Sponsors banner), `CHANGELOG.md`, `SHA256SUMS.txt` (all previously audited files untouched).
diff --git a/HGRInvariance.lean b/HGRInvariance.lean
index 87144c0a6474729490485334307071a37fd666cc..9fe6dc26e875c8a6e11abf73d422d0f64496d327 100644
--- a/HGRInvariance.lean
+++ b/HGRInvariance.lean
@@ -17,9 +17,12 @@
        (`hgr_step_sq` and `hgr_seq_induction`).
     4. Exact pure-Nat parameter certificate at ell_1 = 3523403 / 5000000:
        ell_1^2 / 4 < 1241437 / 10000000 (zero axioms).
+    5. Concrete finite-history proof from the four transition probabilities,
+       with arbitrary (possibly different) adaptive marginal policies, and
+       an equality case at one fair bit.

   Author: @staccoverflow
-  Zero Mathlib, zero Std, zero sorry, zero native_decide, -DautoImplicit=false.
+  No imports. Kernel-checked with -DautoImplicit=false.
 -/

 namespace HGRInvariance
@@ -173,7 +176,7 @@ theorem zero_le_four : R.le R.zero R.four :=
 theorem mul_four_eq (a : R.carrier) : R.mul R.four a = R.add (R.add a a) (R.add a a) := by
   unfold four two
   rw [R.mul_assoc, R.right_distrib, R.right_distrib]
-  simp only [R.mul_comm R.one, R.mul_one]
+  rw [R.mul_comm R.one a, R.mul_one, R.mul_comm R.one, R.mul_one]

 theorem sq_sub_eq (a b : R.carrier) :
     R.sq (R.sub a b) = R.sub (R.add (R.sq a) (R.sq b)) (R.mul R.two (R.mul a b)) := by
@@ -364,6 +367,488 @@ theorem hgr_seq_induction (rho : R.carrier) :
       · rw [he_eq, hvF_eq, hvG_eq]
         exact R.hgr_step_sq hvFk hvGk hvF1 hvG1 hih he1_bd

+/-!
+## Sequential Π₅ from its transition probabilities
+
+Here the one-step estimate and the decompositions in the abstract induction
+are derived from finite sums. We keep the factor 4 on the covariance so the
+entire argument works in the same ordered ring, including at zero variance.
+
+### One bit
+-/
+
+def InUnit (x : R.carrier) : Prop := R.le R.zero x ∧ R.le x R.one
+
+def bitVar (x : R.carrier) := R.mul x (R.sub R.one x)
+
+def tilt (ell x : R.carrier) := R.mul ell (R.bitVar x)
+
+def bitMean (x : R.carrier) (f : Bool → R.carrier) :=
+  R.add (R.mul x (f false)) (R.mul (R.sub R.one x) (f true))
+
+/-- Conditional variance of a one-bit observable. -/
+def noise (x : R.carrier) (f : Bool → R.carrier) :=
+  R.mul (R.bitVar x) (R.sq (R.sub (f false) (f true)))
+
+/-- Signed shift of the mean under the positive tilt. -/
+def response (ell x : R.carrier) (f : Bool → R.carrier) :=
+  R.mul (R.tilt ell x) (R.sub (f false) (f true))
+
+/-- Liu's Example 5, with false denoting zero. Starting from independence, add
+    d to both diagonal cells and subtract d off diagonal, where d = tilt(x) tilt(y). -/
+def kernel (ell x y : R.carrier) (u v : Bool) : R.carrier :=
+  let d := R.mul (R.tilt ell x) (R.tilt ell y)
+  match u, v with
+  | false, false => R.add (R.mul x y) d
+  | false, true  => R.sub (R.mul x (R.sub R.one y)) d
+  | true, false  => R.sub (R.mul (R.sub R.one x) y) d
+  | true, true   => R.add (R.mul (R.sub R.one x) (R.sub R.one y)) d
+
+/-- Conditional expectation under the four transition probabilities. -/
+def bitPair (ell x y : R.carrier) (f : Bool → Bool → R.carrier) :=
+  let term := fun u v => R.mul (R.kernel ell x y u v) (f u v)
+  R.add (R.add (term false false) (term false true))
+        (R.add (term true false) (term true true))
+
+theorem shuffle (a b c d : R.carrier) :
+    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
+  rw [R.mul_assoc, ← R.mul_assoc b c, R.mul_comm b c, R.mul_assoc c b, ← R.mul_assoc]
+
+theorem sq_mul (a b : R.carrier) : R.sq (R.mul a b) = R.mul (R.sq a) (R.sq b) :=
+  R.shuffle a b a b
+
+theorem noise_nonneg {x : R.carrier} (hx : R.InUnit x) (f : Bool → R.carrier) :
+    R.le R.zero (R.noise x f) :=
+  R.mul_nonneg _ _ (R.mul_nonneg _ _ hx.1 (R.sub_nonneg_of_le hx.2)) (R.sq_nonneg _)
+
+/-- Multiply the one-bit variance bound by the variance of the observable.
+    Scaling by two avoids division even when a bit is deterministic. -/
+theorem response_bound (ell : R.carrier) {x : R.carrier} (hx : R.InUnit x)
+    (f : Bool → R.carrier) :
+    R.le (R.sq (R.mul R.two (R.response ell x f))) (R.mul (R.sq ell) (R.noise x f)) := by
+  have h := R.mul_le_mul_of_nonneg_right (R.noise_nonneg hx f) (R.pi5_corr_bound ell x)
+  unfold response tilt
+  rw [R.sq_mul, R.sq_mul, R.sq_mul, R.mul_assoc (R.sq ell)]
+  unfold noise bitVar four at h
+  rw [R.mul_assoc (R.mul R.two R.two), R.mul_assoc (R.sq ell),
+      ← R.mul_assoc (R.mul x _) (R.mul x _)] at h
+  exact h
+
+/-- The two conditional responses give the scaled HGR bound for one prefix pair. -/
+theorem response_pair_bound (ell : R.carrier) {x y : R.carrier}
+    (hx : R.InUnit x) (hy : R.InUnit y) (f g : Bool → R.carrier) :
+    R.le (R.sq (R.mul R.four (R.mul (R.response ell x f) (R.response ell y g))))
+      (R.mul (R.sq (R.sq ell)) (R.mul (R.noise x f) (R.noise y g))) := by
+  have h := R.mul_le_mul_nonneg (R.sq_nonneg _)
+    (R.mul_nonneg _ _ (R.sq_nonneg ell) (R.noise_nonneg hy g))
+    (R.response_bound ell hx f) (R.response_bound ell hy g)
+  rw [R.shuffle (R.sq ell)] at h
+  unfold four
+  rw [R.shuffle, R.sq_mul]
+  exact h
+
+private theorem add_pairs (a b c d : R.carrier) :
+    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
+  rw [R.add_assoc, ← R.add_assoc b c, R.add_comm b c, R.add_assoc c b, ← R.add_assoc]
+
+private theorem sub_mul_add_neg (a b c : R.carrier) :
+    R.mul (R.sub a b) c = R.add (R.mul a c) (R.neg (R.mul b c)) := by
+  rw [R.sub_eq, R.right_distrib, R.neg_mul]
+
+/-- The four conditional outcomes give a product of means plus the response product. -/
+theorem bitPair_product (ell x y : R.carrier) (f g : Bool → R.carrier) :
+    R.bitPair ell x y (fun i j => R.mul (f i) (g j)) =
+      R.add (R.mul (R.bitMean x f) (R.bitMean y g))
+            (R.mul (R.response ell x f) (R.response ell y g)) := by
+  dsimp only [bitPair, kernel]
+  rw [R.right_distrib, R.sub_mul_add_neg (R.mul x _), R.sub_mul_add_neg (R.mul _ y),
+      R.right_distrib]
+  rw [R.add_pairs (R.mul _ _) (R.mul _ _),
+      R.add_pairs (R.mul _ _) (R.neg _), R.add_pairs]
+  refine congr (congrArg R.add ?_) ?_
+  · unfold bitMean
+    rw [R.right_distrib, R.left_distrib, R.left_distrib,
+        R.shuffle x y, R.shuffle x (R.sub R.one y),
+        R.shuffle (R.sub R.one x) y, R.shuffle (R.sub R.one x) (R.sub R.one y)]
+  · unfold response
+    rw [R.shuffle (R.tilt ell x) _ (R.tilt ell y), R.sub_eq (f false), R.sub_eq (g false)]
+    conv =>
+      rhs
+      simp only [R.right_distrib, R.left_distrib, R.mul_neg, R.neg_mul, R.neg_neg]
+
+/-- The conditional second moment splits exactly, including at deterministic bits. -/
+theorem bitMean_sq (x : R.carrier) (f : Bool → R.carrier) :
+    R.bitMean x (fun i => R.sq (f i)) = R.add (R.sq (R.bitMean x f)) (R.noise x f) := by
+  let y := R.sub R.one x
+  have h : R.add x y = R.one := by
+    unfold y
+    rw [R.sub_eq, R.add_comm R.one, ← R.add_assoc, R.add_neg, R.zero_add]
+  have hx : R.add (R.sq x) (R.mul x y) = x := by
+    rw [sq, ← R.left_distrib, h, R.mul_one]
+  have hy : R.add (R.sq y) (R.mul x y) = y := by
+    rw [sq, R.mul_comm x y, ← R.left_distrib, R.add_comm y x, h, R.mul_one]
+  unfold bitMean noise bitVar
+  rw [R.sq_add_eq, R.sq_mul, R.sq_mul, R.shuffle x (f false),
+      R.sq_sub_eq (f false) (f true),
+      R.sub_eq (R.add _ _), R.left_distrib, R.mul_neg, ← R.mul_assoc (R.mul x y) R.two,
+      R.mul_comm (R.mul x y) R.two, R.mul_assoc R.two, R.add_pairs,
+      R.add_neg, R.add_zero, R.left_distrib, R.add_pairs,
+      ← R.right_distrib, ← R.right_distrib, hx, hy]
+
+private theorem tilt_range {ell x : R.carrier} (he : R.InUnit ell) (hx : R.InUnit x) :
+    R.le R.zero (R.tilt ell x) ∧ R.le (R.tilt ell x) x ∧ R.le (R.tilt ell x) (R.sub R.one x) := by
+  have hc := R.sub_nonneg_of_le hx.2
+  have hcx : R.le (R.sub R.one x) R.one := by
+    have h := R.add_le_add_left (R.sub R.one x) _ _ hx.1
+    rwa [R.add_zero, R.sub_eq, R.add_assoc, R.add_comm (R.neg x), R.add_neg, R.add_zero, ← R.sub_eq] at h
+  have hv := R.mul_nonneg _ _ hx.1 hc
+  have ht := R.mul_le_mul_of_nonneg_right hv he.2
+  rw [R.mul_comm R.one, R.mul_one] at ht
+  refine ⟨R.mul_nonneg _ _ he.1 hv, R.le_trans _ _ _ ht ?_, R.le_trans _ _ _ ht ?_⟩
+  · have h := R.mul_le_mul_of_nonneg_left hx.1 hcx
+    rwa [R.mul_one] at h
+  · have h := R.mul_le_mul_of_nonneg_right hc hx.2
+    rwa [R.mul_comm R.one, R.mul_one] at h
+
+/-- All four transition probabilities are nonnegative, including at deterministic nodes. -/
+theorem kernel_nonneg {ell x y : R.carrier} (he : R.InUnit ell) (hx : R.InUnit x)
+    (hy : R.InUnit y) (i j : Bool) : R.le R.zero (R.kernel ell x y i j) := by
+  obtain ⟨ha, hax, hac⟩ := R.tilt_range he hx
+  obtain ⟨hb, hby, hbc⟩ := R.tilt_range he hy
+  have hxc := R.sub_nonneg_of_le hx.2
+  have hyc := R.sub_nonneg_of_le hy.2
+  cases i <;> cases j
+  · exact R.add_nonneg (R.mul_nonneg _ _ hx.1 hy.1) (R.mul_nonneg _ _ ha hb)
+  · exact R.sub_nonneg_of_le (R.mul_le_mul_nonneg ha hyc hax hbc)
+  · exact R.sub_nonneg_of_le (R.mul_le_mul_nonneg ha hy.1 hac hby)
+  · exact R.add_nonneg (R.mul_nonneg _ _ hxc hyc) (R.mul_nonneg _ _ ha hb)
+
+private theorem bitPair_add (ell x y : R.carrier) (f g : Bool → Bool → R.carrier) :
+    R.bitPair ell x y (fun i j => R.add (f i j) (g i j)) =
+    R.add (R.bitPair ell x y f) (R.bitPair ell x y g) := by
+  unfold bitPair
+  dsimp only
+  simp only [R.left_distrib]
+  rw [R.add_pairs (R.mul _ (f false false)) (R.mul _ (g false false)),
+      R.add_pairs (R.mul _ (f true false)) (R.mul _ (g true false)), R.add_pairs]
+
+/-! ### Joint and marginal expectations on finite histories -/
+
+/-- A length-indexed history. The last coordinate is the right component. -/
+def Bits : Nat → Type
+  | 0 => Unit
+  | n + 1 => Bits n × Bool
+
+/-- Conditional probabilities of a zero, indexed by a side's own past. -/
+abbrev Policy := (n : Nat) → Bits n → {x : R.carrier // R.InUnit x}
+
+/-- Marginal expectation by successive conditioning on the last bit. -/
+def mean (X : R.Policy) : (n : Nat) → (Bits n → R.carrier) → R.carrier
+  | 0, f => f ()
+  | n + 1, f => mean X n (fun a => R.bitMean (X n a).val (fun i => f (a, i)))
+
+/-- The joint law starts with the empty pair and uses the four cells of Π₅ at each step. -/
+def joint (ell : R.carrier) (X Y : R.Policy) :
+    (n : Nat) → (Bits n → Bits n → R.carrier) → R.carrier
+  | 0, f => f () ()
+  | n + 1, f => joint ell X Y n (fun a b =>
+      R.bitPair ell (X n a).val (Y n b).val (fun i j => f (a, i) (b, j)))
+
+private theorem joint_congr (ell : R.carrier) (X Y : R.Policy) (n : Nat)
+    {f g : Bits n → Bits n → R.carrier} (h : ∀ a b, f a b = g a b) :
+    R.joint ell X Y n f = R.joint ell X Y n g := by
+  induction n with
+  | zero => exact h () ()
+  | succ n ih =>
+    rw [joint, joint]
+    apply ih
+    intro a b
+    simp only [bitPair]
+    erw [h, h, h, h]
+
+private theorem joint_add (ell : R.carrier) (X Y : R.Policy) (n : Nat)
+    (f g : Bits n → Bits n → R.carrier) :
+    R.joint ell X Y n (fun a b => R.add (f a b) (g a b)) =
+    R.add (R.joint ell X Y n f) (R.joint ell X Y n g) := by
+  induction n with
+  | zero => rfl
+  | succ n ih =>
+    rw [joint, joint, joint, ← ih]
+    apply R.joint_congr
+    intro a b
+    exact R.bitPair_add ell _ _ (fun i j => f (a, i) (b, j)) (fun i j => g (a, i) (b, j))
+
+private theorem bitMean_one (x : R.carrier) :
+    R.bitMean x (fun _ => R.one) = R.one := by
+  unfold bitMean
+  rw [R.mul_one, R.mul_one, R.sub_eq, R.add_comm R.one, ← R.add_assoc, R.add_neg, R.zero_add]
+
+private theorem response_one (ell x : R.carrier) :
+    R.response ell x (fun _ => R.one) = R.zero := by
+  unfold response
+  rw [R.sub_self, R.mul_zero]
+
+private theorem bitPair_congr (ell x y : R.carrier) {f g : Bool → Bool → R.carrier}
+    (h : ∀ i j, f i j = g i j) : R.bitPair ell x y f = R.bitPair ell x y g := by
+  dsimp only [bitPair]
+  rw [h, h, h, h]
+
+/-- Left marginal for every observable. -/
+theorem joint_left (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f : Bits n → R.carrier) :
+    R.joint ell X Y n (fun a _ => f a) = R.mean X n f := by
+  induction n with
+  | zero => rfl
+  | succ n ih =>
+    rw [joint, mean, ← ih]
+    apply R.joint_congr
+    intro a b
+    have h := R.bitPair_product ell (X n a).val (Y n b).val
+      (fun i => f (a, i)) (fun _ => R.one)
+    rw [R.bitMean_one, R.response_one, R.mul_one, R.mul_zero, R.add_zero] at h
+    exact Eq.trans (R.bitPair_congr _ _ _ (fun _ _ => (R.mul_one _).symm)) h
+
+/-- Right marginal for every observable. -/
+theorem joint_right (ell : R.carrier) (X Y : R.Policy) (n : Nat) (g : Bits n → R.carrier) :
+    R.joint ell X Y n (fun _ b => g b) = R.mean Y n g := by
+  induction n with
+  | zero => rfl
+  | succ n ih =>
+    rw [joint, mean, ← ih]
+    apply R.joint_congr
+    intro a b
+    have h := R.bitPair_product ell (X n a).val (Y n b).val
+      (fun _ => R.one) (fun j => g (b, j))
+    rw [R.bitMean_one, R.response_one, R.mul_comm R.one, R.mul_one, R.zero_mul,
+        R.add_zero] at h
+    refine Eq.trans (R.bitPair_congr _ _ _ ?_) h
+    intro i j
+    rw [R.mul_comm R.one, R.mul_one]
+
+-- Lift marginal identities to a joint law with a dummy second coordinate.
+private theorem mean_congr (X : R.Policy) (n : Nat) {f g : Bits n → R.carrier}
+    (h : ∀ a, f a = g a) : R.mean X n f = R.mean X n g := by
+  rw [← R.joint_left R.zero X X n f, ← R.joint_left R.zero X X n g]
+  exact R.joint_congr _ _ _ _ (fun a _ => h a)
+
+private theorem mean_add (X : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
+    R.mean X n (fun a => R.add (f a) (g a)) = R.add (R.mean X n f) (R.mean X n g) := by
+  rw [← R.joint_left R.zero X X n f, ← R.joint_left R.zero X X n g,
+      ← R.joint_add, R.joint_left]
+
+/-- The total joint mass is one at every depth. -/
+theorem joint_one (ell : R.carrier) (X Y : R.Policy) (n : Nat) :
+    R.joint ell X Y n (fun _ _ => R.one) = R.one := by
+  rw [R.joint_left ell X Y n (fun _ => R.one)]
+  induction n with
+  | zero => rfl
+  | succ n ih =>
+    rw [mean]
+    exact Eq.trans (R.mean_congr X n (g := fun _ => R.one) (fun a =>
+      R.bitMean_one (X n a).val)) ih
+
+/-- Every nonnegative observable has nonnegative joint expectation. -/
+theorem joint_nonneg {ell : R.carrier} (he : R.InUnit ell) (X Y : R.Policy)
+    (n : Nat) (f : Bits n → Bits n → R.carrier) (hf : ∀ a b, R.le R.zero (f a b)) :
+    R.le R.zero (R.joint ell X Y n f) := by
+  induction n with
+  | zero => exact hf () ()
+  | succ n ih =>
+    rw [joint]
+    apply ih
+    intro a b
+    have cell := fun i j => R.mul_nonneg _ _
+      (R.kernel_nonneg he (X n a).property (Y n b).property i j) (hf (a, i) (b, j))
+    exact R.add_nonneg (R.add_nonneg (cell false false) (cell false true))
+      (R.add_nonneg (cell true false) (cell true true))
+
+/-! ### Closure under weighted sums of prefix pairs -/
+
+/-- A covariance and two nonnegative second moments satisfying the scaled bound. -/
+private def Controls (ell c u v : R.carrier) : Prop :=
+  R.le R.zero u ∧ R.le R.zero v ∧
+  R.le (R.sq (R.mul R.four c)) (R.mul (R.sq (R.sq ell)) (R.mul u v))
+
+private theorem controls_add {ell c u v d s t : R.carrier}
+    (hc : R.Controls ell c u v) (hd : R.Controls ell d s t) :
+    R.Controls ell (R.add c d) (R.add u s) (R.add v t) := by
+  refine ⟨R.add_nonneg hc.1 hd.1, R.add_nonneg hc.2.1 hd.2.1, ?_⟩
+  rw [R.left_distrib]
+  exact R.hgr_step_sq hc.1 hc.2.1 hd.1 hd.2.1 hc.2.2 hd.2.2
+
+private theorem controls_weight {ell c u v p : R.carrier}
+    (hp : R.le R.zero p) (h : R.Controls ell c u v) :
+    R.Controls ell (R.mul p c) (R.mul p u) (R.mul p v) := by
+  refine ⟨R.mul_nonneg _ _ hp h.1, R.mul_nonneg _ _ hp h.2.1, ?_⟩
+  have hw := R.mul_le_mul_of_nonneg_left (R.sq_nonneg p) h.2.2
+  rw [← R.mul_assoc R.four, R.mul_comm R.four p, R.mul_assoc p, R.sq_mul,
+      R.shuffle p u p v, ← R.mul_assoc (R.sq (R.sq ell)), R.mul_comm (R.sq (R.sq ell)),
+      R.mul_assoc (R.mul p p)]
+  exact hw
+
+/-- Sum a pointwise estimate against the actual joint law of the prefixes. -/
+private theorem joint_controls {ell : R.carrier} (he : R.InUnit ell)
+    (X Y : R.Policy) (n : Nat) (c u v : Bits n → Bits n → R.carrier)
+    (h : ∀ a b, R.Controls ell (c a b) (u a b) (v a b)) :
+    R.Controls ell (R.joint ell X Y n c) (R.joint ell X Y n u) (R.joint ell X Y n v) := by
+  induction n with
+  | zero => exact h () ()
+  | succ n ih =>
+    rw [joint, joint, joint]
+    apply ih
+    intro a b
+    have cell := fun i j => R.controls_weight
+      (R.kernel_nonneg he (X n a).property (Y n b).property i j) (h (a, i) (b, j))
+    exact R.controls_add (R.controls_add (cell false false) (cell false true))
+      (R.controls_add (cell true false) (cell true true))
+
+/-! ### Total covariance, total variance and the sequential bound -/
+
+def variance (X : R.Policy) (n : Nat) (f : Bits n → R.carrier) :=
+  R.sub (R.mean X n (fun a => R.sq (f a))) (R.sq (R.mean X n f))
+
+def covariance (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :=
+  R.sub (R.joint ell X Y n (fun a b => R.mul (f a) (g b)))
+        (R.mul (R.mean X n f) (R.mean Y n g))
+
+/-- Conditional mean given the first n bits. -/
+def project (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) (a : Bits n) :=
+  R.bitMean (X n a).val (fun i => f (a, i))
+
+def residualVar (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) (a : Bits n) :=
+  R.noise (X n a).val (fun i => f (a, i))
+
+def residualCov (ell : R.carrier) (X Y : R.Policy) (n : Nat) (f g : Bits (n+1) → R.carrier)
+    (a b : Bits n) :=
+  R.mul (R.response ell (X n a).val (fun i => f (a, i)))
+        (R.response ell (Y n b).val (fun j => g (b, j)))
+
+private theorem add_sub_swap (a b c : R.carrier) :
+    R.sub (R.add a b) c = R.add (R.sub a c) b := by
+  rw [R.sub_eq, R.sub_eq, R.add_assoc, R.add_comm b, ← R.add_assoc]
+
+/-- Law of total variance for the concrete marginal recursion. -/
+theorem variance_succ (X : R.Policy) (n : Nat) (f : Bits (n+1) → R.carrier) :
+    R.variance X (n+1) f =
+      R.add (R.variance X n (R.project X n f)) (R.mean X n (R.residualVar X n f)) := by
+  unfold variance
+  rw [mean, mean, ← R.add_sub_swap, ← R.mean_add]
+  apply congrArg (fun z => R.sub z (R.sq (R.mean X n (R.project X n f))))
+  apply R.mean_congr
+  intro a
+  exact R.bitMean_sq (X n a).val (fun i => f (a, i))
+
+/-- Law of total covariance with the response product computed from the four cells. -/
+theorem covariance_succ (ell : R.carrier) (X Y : R.Policy) (n : Nat)
+    (f g : Bits (n+1) → R.carrier) :
+    R.covariance ell X Y (n+1) f g =
+      R.add (R.covariance ell X Y n (R.project X n f) (R.project Y n g))
+        (R.joint ell X Y n (R.residualCov ell X Y n f g)) := by
+  unfold covariance
+  rw [joint, mean, mean, ← R.add_sub_swap, ← R.joint_add]
+  apply congrArg (fun z => R.sub z
+    (R.mul (R.mean X n (R.project X n f)) (R.mean Y n (R.project Y n g))))
+  apply R.joint_congr
+  intro a b
+  exact R.bitPair_product ell (X n a).val (Y n b).val
+    (fun i => f (a, i)) (fun j => g (b, j))
+
+private theorem residual_controls {ell : R.carrier} (he : R.InUnit ell)
+    (X Y : R.Policy) (n : Nat) (f g : Bits (n+1) → R.carrier) :
+    R.Controls ell (R.joint ell X Y n (R.residualCov ell X Y n f g))
+      (R.mean X n (R.residualVar X n f)) (R.mean Y n (R.residualVar Y n g)) := by
+  rw [← R.joint_left ell X Y n, ← R.joint_right ell X Y n]
+  apply R.joint_controls he
+  intro a b
+  exact ⟨R.noise_nonneg (X n a).property (fun i => f (a, i)),
+         R.noise_nonneg (Y n b).property (fun j => g (b, j)),
+         R.response_pair_bound ell (X n a).property (Y n b).property
+           (fun i => f (a, i)) (fun j => g (b, j))⟩
+
+private theorem seq_controls {ell : R.carrier} (he : R.InUnit ell)
+    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
+    R.Controls ell (R.covariance ell X Y n f g) (R.variance X n f) (R.variance Y n g) := by
+  induction n with
+  | zero =>
+    unfold covariance variance
+    rw [joint, mean, mean, mean, mean, R.sub_self, R.sub_self, R.sub_self]
+    refine ⟨R.le_refl _, R.le_refl _, ?_⟩
+    rw [R.mul_zero, sq, R.mul_zero, R.mul_zero]
+    exact R.le_refl _
+  | succ n ih =>
+    rw [R.covariance_succ, R.variance_succ, R.variance_succ]
+    exact R.controls_add (ih (R.project X n f) (R.project Y n g))
+      (R.residual_controls he X Y n f g)
+
+/-- Maximal correlation for sequential Π₅. Both sides may use different adaptive
+    conditional probabilities. Over the reals this says
+    Cov(f,g)² ≤ (ell²/4)² Var(f) Var(g), with no division by a variance. -/
+theorem pi5_sequential_hgr {ell : R.carrier} (he : R.InUnit ell)
+    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier) :
+    R.le (R.sq (R.mul R.four (R.covariance ell X Y n f g)))
+      (R.mul (R.sq (R.sq ell)) (R.mul (R.variance X n f) (R.variance Y n g))) :=
+  (R.seq_controls he X Y n f g).2.2
+
+private theorem neg_zero : R.neg R.zero = R.zero := by
+  have h := R.add_neg R.zero
+  rwa [R.zero_add] at h
+
+/-- Second-moment form for centered observables. -/
+theorem pi5_sequential_centered {ell : R.carrier} (he : R.InUnit ell)
+    (X Y : R.Policy) (n : Nat) (f g : Bits n → R.carrier)
+    (hf : R.mean X n f = R.zero) (hg : R.mean Y n g = R.zero) :
+    R.le (R.sq (R.mul R.four (R.joint ell X Y n (fun a b => R.mul (f a) (g b)))))
+      (R.mul (R.sq (R.sq ell))
+        (R.mul (R.mean X n (fun a => R.sq (f a))) (R.mean Y n (fun b => R.sq (g b))))) := by
+  have h := R.pi5_sequential_hgr he X Y n f g
+  simp only [covariance, variance, hf, hg, sq, R.mul_zero, R.sub_eq, R.neg_zero, R.add_zero] at h
+  exact h
+
+/-! ### Equality at a fair first bit -/
+
+/-- Constant coin and sign observable used to witness sharpness. -/
+def coin (x : R.carrier) (hx : R.InUnit x) : R.Policy := fun _ _ => ⟨x, hx⟩
+
+def signBit : Bool → R.carrier
+  | false => R.one
+  | true => R.neg R.one
+
+def firstSign (a : Bits 1) : R.carrier := R.signBit a.2
+
+/-- A fair first bit attains the coefficient. In a ring with a half h,
+    the sign has mean zero and variance one, and 4 times its covariance
+    with the other side's sign is exactly ell². -/
+theorem pi5_fair_sharp (ell h : R.carrier) (hh : R.InUnit h) (hf : R.add h h = R.one) :
+    let X := R.coin h hh
+    R.mean X 1 R.firstSign = R.zero ∧
+    R.variance X 1 R.firstSign = R.one ∧
+    R.mul R.four (R.covariance ell X X 1 R.firstSign R.firstSign) = R.sq ell := by
+  intro X
+  have hc : R.sub R.one h = h := by
+    rw [← hf, R.sub_eq, R.add_assoc, R.add_neg, R.add_zero]
+  have hm : R.bitMean h R.signBit = R.zero := by
+    dsimp only [bitMean, signBit]
+    rw [hc, R.mul_neg, R.mul_one, R.add_neg]
+  have hs : R.bitMean h (fun i => R.sq (R.signBit i)) = R.one := by
+    dsimp only [bitMean, signBit, sq]
+    rw [R.neg_mul, R.mul_neg R.one, R.neg_neg, R.mul_one, hc, R.mul_one, hf]
+  have ht : R.mul R.two h = R.one := by
+    unfold two
+    rw [R.right_distrib, R.mul_comm R.one, R.mul_one, hf]
+  have hr : R.mul R.two (R.response ell h R.signBit) = ell := by
+    dsimp only [response, tilt, bitVar, signBit]
+    rw [hc, R.sub_eq R.one, R.neg_neg]
+    change R.mul R.two (R.mul (R.mul ell (R.mul h h)) R.two) = ell
+    rw [← R.mul_assoc ell h, R.mul_assoc (R.mul ell h) h, R.mul_comm h R.two,
+        ht, R.mul_one, ← R.mul_assoc, R.mul_comm R.two ell, R.mul_assoc, ht, R.mul_one]
+  refine ⟨hm, ?_, ?_⟩
+  · change R.sub (R.bitMean h (fun i => R.sq (R.signBit i))) (R.sq (R.bitMean h R.signBit)) = _
+    rw [hs, hm, sq, R.mul_zero, R.sub_eq, R.neg_zero, R.add_zero]
+  · change R.mul R.four (R.sub (R.bitPair ell h h (fun i j => R.mul (R.signBit i) (R.signBit j)))
+      (R.mul (R.bitMean h R.signBit) (R.bitMean h R.signBit))) = _
+    rw [R.bitPair_product, hm, R.mul_zero, R.zero_add, R.sub_eq, R.neg_zero, R.add_zero]
+    unfold four
+    rw [R.shuffle, hr]
+
 end OrdRing

 /-- Exact pure-Nat certificate for the certified parameter `ell_1 = 3523403 / 5000000`:
@@ -379,4 +864,18 @@ theorem ell1_hgr_bound_exact :
 #print axioms HGRInvariance.OrdRing.hgr_seq_induction
 #print axioms HGRInvariance.ell1_hgr_bound_exact

+#print axioms HGRInvariance.OrdRing.kernel_nonneg
+#print axioms HGRInvariance.OrdRing.bitPair_product
+#print axioms HGRInvariance.OrdRing.bitMean_sq
+#print axioms HGRInvariance.OrdRing.response_pair_bound
+#print axioms HGRInvariance.OrdRing.joint_left
+#print axioms HGRInvariance.OrdRing.joint_right
+#print axioms HGRInvariance.OrdRing.joint_one
+#print axioms HGRInvariance.OrdRing.joint_nonneg
+#print axioms HGRInvariance.OrdRing.variance_succ
+#print axioms HGRInvariance.OrdRing.covariance_succ
+#print axioms HGRInvariance.OrdRing.pi5_sequential_hgr
+#print axioms HGRInvariance.OrdRing.pi5_sequential_centered
+#print axioms HGRInvariance.OrdRing.pi5_fair_sharp
+
 end HGRInvariance
diff --git a/README.md b/README.md
index 9c74ebddc47986fe27dc2241218cec5ae4caa4cb..1a1c76c06b183fc7b4908a9fb26f8fa55f0b1ff5 100644
--- a/README.md
+++ b/README.md
@@ -22,12 +22,12 @@ Author: `@staccoverflow`

 ## Contents

-- `UnionClosedCore.lean` (`500L`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): **13/13 theorems depend on ZERO axioms** (not even `propext`, `Classical.choice`, or `Quot.sound`). Formalizes the full algebraic Universal Barrier Lemma (`C_3(P)` and `C_2(P)` couplings, three-point measure, independent protocol entropy, `w0 >= gamma/(2m)`, `m >= m_hat` scaled), plus exact pure-`Nat` proofs of `c1_strictly_beats_costa_sadhu` (`+24916011/5000000000000000`), `c1_parameters_valid`, and `b_c_upper_bound_exact` (9-term `atanh` at `x = 690908/1000000` proving `b_c < 38288526/100000000`).
-- `HGRInvariance.lean` (`382L`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): **6/6 headline theorems depend on ZERO axioms**. Formalizes the purely multiplicative `OrdRing` algebraic core of the HGR Maximal Correlation Invariance Theorem for sequential Liu Example 5 protocols (`Pi_{5, ell}`): `four_var_le_one`, `pi5_corr_bound`, zero-sqrt `R^2` Cauchy-Schwarz (`sq_add_le_prod_add`), one-step and `k`-step orthogonal-decomposition induction (`hgr_step_sq`, `hgr_seq_induction`), and exact pure-`Nat` parameter certificate `ell1_hgr_bound_exact` (`ell_1^2 / 4 < 1241437 / 10000000`).
+- [UnionClosedCore.lean](UnionClosedCore.lean) checks algebraic steps of the barrier argument and exact rational certificates for the improvement and ceiling. Its 13 public theorems and 13 private helpers have zero axiom dependencies. The weight theorem `universal_barrier_w0_ge` takes the limiting inequality `γ ≤ 2mw₀` as an explicit hypothesis.
+- [HGRInvariance.lean](HGRInvariance.lean) proves the **sharp sequential HGR bound** for Liu's Example 5. For arbitrary finite histories and two adaptive policies, `pi5_sequential_hgr` gives `(4 Cov(F,G))² ≤ ℓ⁴ Var(F) Var(G)`. The signs of two coupled fair bits attain equality (`pi5_fair_sharp`). Lean 4.37.1 checks all 64 theorems, including private helpers, with zero axiom dependencies and no imports.
 - `certify_improved_bound.py`: 60-digit `mpmath.iv` interval-arithmetic + analytic tail verifier covering every pointwise and helper inequality (zero numerical-only gaps).
 - `PROOF_AND_BARRIER.md`: complete statement and proof of the Universal Barrier Lemma plus summary of all certified inequalities and exploratory tests.
 - `ASSUMPTIONS.md`: verified timeline of constants through December 2026 and exact statement of the ceilings.
-- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.
+- `SHA256SUMS.txt`: SHA-256 checksums for the listed source and documentation files.

 ## Reproducing the Certification

@@ -54,7 +54,7 @@ ALL CHECKS PASSED: c_UC >= 7657705199/20000000000 = 0.382885259950000

 - The proof relies on the analytic reduction in Costa and Sadhu (arXiv:2610.02295, Sections 2 and 6) combined with the complete 60-digit `mpmath.iv` + analytic tail verification in `certify_improved_bound.py`.
 - The algebraic Universal Barrier Lemma (`C_3(P)` and `C_2(P)`), parameter improvement (`c_1 - c_0`), and ceiling bound (`b_c < 0.38288526`) are formalized in standalone zero-import, zero-axiom Lean `4.37.1` (`UnionClosedCore.lean`). The 60-digit `mpmath.iv` analytic tails for Lemmas 6.1 and 6.2 are computer-assisted interval-arithmetic proofs (not yet ported to Lean 4).
-- `HGRInvariance.lean` formalizes the abstract `OrdRing` algebraic induction step (`hgr_step_sq` and `hgr_seq_induction` take the orthogonal decomposition hypotheses as inputs), the variance/correlation bounds, and the pure-`Nat` parameter certificate; the concrete probability space and conditional expectation `E[F * G]` for `Pi_{5, ell}` are not formalized inside that file.
+- `HGRInvariance.lean` constructs the joint and marginal expectations by finite recursion over bits. It derives the variance and covariance decompositions used in the HGR estimate. The input is a pair of policies giving the probability of zero at each prefix, over the file's `OrdRing`. Instantiation with the reals and conversion from an external probability measure to a policy remain outside this file. The sharp HGR factor does not change the certified union-closed constant.
 - Closing the full gap from `0.38288525995` to Frankl's conjectured `1/2` remains open; the Universal Barrier Lemma shows any further advance past `0.3828852599667977965582...` must leave the `w_0 * Pi_0 + sum w_j * Pi_j` (`K_j = C_3` or `C_2`) class in Liu's Proposition 2.2.

 ## License
diff --git a/SHA256SUMS.txt b/SHA256SUMS.txt
index f1707ae61016437aa98d2ca36564bae9a935fca8..80e10f8ac0538247086964dcb81c731f8d0a6e58 100644
--- a/SHA256SUMS.txt
+++ b/SHA256SUMS.txt
@@ -1,8 +1,8 @@
 91d72a5350415cc5640b084bd941c63a9526b4062ed5c0507981721376132427  ASSUMPTIONS.md
-ff0dc16594808246becfae342ae96d070180d9cc97e7dcb362d1c5acfd36a7ce  CHANGELOG.md
-00c91527e36837500a510bb39dd9f5c5b1a9e21c10bbffd222c7aefc633db301  HGRInvariance.lean
+ebb32ccedb47591c1ea6b4637a2222ad9de73ab932cd79d1eb1f9002323c2cbf  CHANGELOG.md
+dd4332fe91d49b9a60f37739823df021b7aa466320c36cf75557752c28ad77f1  HGRInvariance.lean
 4e2e157a5ec0f1975c8df9b371ae836ab732e1747d64b41c6f70fdae2c144227  LICENSE
 615989471324231bb4eb1b6e99d236815394be5de7a9f97ffaa712acb288a18b  PROOF_AND_BARRIER.md
-08e61853591799acc44df60bdd2aaec984d13ffc5e57860d0938ce80214d2842  README.md
+1400a6eb54f15194b3250b50f6a146f572144094d6bc9e608c4c7a0885834648  README.md
 21ce1f49484c666cfae03334402fd5c23b97f7a37155cf3d566bb4fce0117146  UnionClosedCore.lean
 ce295e0f69904efdf297b5ef97310f04f27715e563a76b4426f05001ed4e3b77  certify_improved_bound.py
```

</details>
