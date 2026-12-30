> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# union-closed-038288525995

[**V3 results and proofs**](NEXT_STEP_RESULT_V3.md) give **`c_UC ≥ 0.401110805350696172`** using 134,412 exact corner tests and 179,102 supporting planes. The report proves a separate limit on this certificate method and states which steps Lean checks.

[**V2 results and proofs**](NEXT_STEP_RESULT_V2.md) cover the exact product-entropy endpoint, the two-step resampling bound **`c_UC ≥ 0.400000994930761064`**, and the sharp rational HGR coefficient at every positive depth. Lean verifies the HGR theorem and integer certificates. The Frankl arguments also use real analysis and, for resampling, an exact table check in Python.

## Verify the checkout

Run from the repository root with Lean 4.37.1 on `PATH`, Python 3.9+ and either `sha256sum` or `shasum`.

```sh
python3 -I -B ci/verify.py
```

The [gate](ci/verify.py) checks all files before and after replay. It audits 157 named theorems independently and compares all 274 compiled theorems, including generated helpers, against the [contract](ci/contract.json). It checks exact axiom sets, theorem types, the shared parameters, the V3 limiting corner and all four Python transcripts. See the [local verification report](P0_FIX_RESULT.md) for the scope of these checks.

For offline replay, install `mpmath==1.3.0` in an environment outside the checkout that the isolated interpreter can access. Otherwise the gate downloads the pinned pure-Python wheel from PyPI, verifies its SHA-256 and loads it from temporary storage for the original certificate only. The V2 and V3 table checks use the standard library.

## Original rational certificate

The original certificate for Frankl's Union-Closed Sets Conjecture (1979) gives

$$c_{\mathrm{UC}} \ge \frac{7657705199}{20000000000} = 0.38288525995$$

Author: `@staccoverflow`

### Summary of the original result

1. **Strict rational improvement over Costa and Sadhu (Oct 2026, arXiv:2610.02295, Theorem 1.2):**
   - Costa–Sadhu bound: `c_UC >= 1914426274833989 / 5000000000000000 = 0.3828852549667978`.
   - Original certificate: `c_UC >= 7657705199 / 20000000000 = 0.38288525995`.
   - Improvement: `+24916011 / 5000000000000000 = +4.9832022e-9`.
   - A rational witness gives `b_c ≤ 0.3828852599667977965582046`, leaving a gap of at most `1.67977965582046e-11` to this ceiling.
   - Parameters: `ell_1 = 3523403 / 5000000 = 0.7046806`, `m_1 = 12342294801 / 20000000000`, `alpha_1 = 1 / (2 m_1) + 1 / 10^11`, `beta_1 = 1 - alpha_1`.

2. **Stronger Universal Barrier Lemma (beyond Costa-Sadhu Theorem 7.1):**
   - Proves that NO convex combination `w_0 * Pi_0 + sum_{j>=1} w_j * Pi_j` of the independent protocol `Pi_0` with ANY conditionally i.i.d. protocols `Pi_j` (`K_j(mu) = C_3(mu)`) or symmetric-coupling protocols (`K_j(mu) = C_2(mu)`, e.g. Sawin's `Pi_max`) can beat `b_c = 0.3828852599667977965582...` in Liu's Proposition 2.2, even without replacing `H(Pi_j(0,0))` by a product `psi_j(x) psi_j(y)`.

## Contents

- [UnionClosedCore.lean](UnionClosedCore.lean) checks algebraic steps of the barrier argument and exact rational certificates for the improvement and ceiling. Its 13 public theorems and 13 private helpers have zero axiom dependencies. The weight theorem `universal_barrier_w0_ge` takes the limiting inequality `γ ≤ 2mw₀` as an explicit hypothesis.
- [HGRInvariance.lean](HGRInvariance.lean) proves the **sharp sequential HGR bound** for Liu's Example 5. For arbitrary finite histories and two adaptive policies, `pi5_sequential_hgr` gives `(4 Cov(F,G))² ≤ ℓ⁴ Var(F) Var(G)`. With the concrete `Rat` instance, `ell₂_optimal` establishes the best uniform coefficient at each positive depth. Of 75 theorems, 68 have empty axiom sets and seven use only the three standard axioms.
- [EntropyEndpoint.lean](EntropyEndpoint.lean) checks the 320 polynomial coefficients, log bounds, rational rounding and small-entropy constants with 56 zero-axiom theorems, including general finite-series and rounding proofs and the V3 limiting corner.
- [audit_v2.py](audit_v2.py) compiles and audits all 157 theorems in the three standalone Lean 4.37.1 files.
- [certify_resampling_v3.py](certify_resampling_v3.py) checks the [V3 table](resampling_v3.json) and rules out the next unit of the fixed table on the 18-decimal grid.
- [certify_two_step.py](certify_two_step.py) checks the shifted conditional resampling inequalities using the original Yang–Zhang table.
- [certify_improved_bound.py](certify_improved_bound.py) checks rational parameters, analytic tail conditions and 60-digit interval bounds under the Costa–Sadhu reductions. On the compact remainder it tries two monotonicity-based bounds, then an interval mean-value bound, then subdivision. [Section 2](PROOF_AND_BARRIER.md) gives the bounds and coverage counts.
- `PROOF_AND_BARRIER.md`: complete statement and proof of the Universal Barrier Lemma plus summary of all certified inequalities and exploratory tests.
- `ASSUMPTIONS.md`: historical context for the original proof. See the V2 report for later results.
- [SHA256SUMS.txt](SHA256SUMS.txt) covers every checkout file except itself and Git metadata. The V3 report retains the script hashes from its original run.

## Reproducing V3 and V2

Use Lean 4.37.1 and Python 3.9 or later. Both table verifiers use the Python standard library.

```sh
python3 -I -B audit_v2.py
python3 -I -B certify_resampling_v3.py
python3 -I -B certify_two_step.py
```

## Reproducing the original certificate

The standalone interval command requires `mpmath==1.3.0` in the isolated Python environment.

```bash
# Lean 4.37.1 zero-import, zero-axiom Universal Barrier & ceiling proof
lean -DautoImplicit=false -DwarningAsError=true UnionClosedCore.lean

# Lean 4.37.1 zero-import HGR proof, including the concrete Rat specialization
lean -DautoImplicit=false -DwarningAsError=true HGRInvariance.lean

# 60-digit mpmath.iv interval-arithmetic verifier
python3 -I -B certify_improved_bound.py
```

The final command should exit with code `0` and print this last line.

```text
ALL CHECKS PASSED: c_UC >= 7657705199/20000000000 = 0.382885259950000
```

## Scope of the original proof

- The proof relies on the analytic reduction in Costa and Sadhu (arXiv:2610.02295, Sections 2 and 6) combined with the complete 60-digit `mpmath.iv` + analytic tail verification in `certify_improved_bound.py`.
- The algebraic Universal Barrier Lemma (`C_3(P)` and `C_2(P)`), parameter improvement (`c_1 - c_0`), and ceiling bound (`b_c < 0.38288526`) are formalized in standalone zero-import, zero-axiom Lean `4.37.1` (`UnionClosedCore.lean`). The 60-digit `mpmath.iv` analytic tails for Lemmas 6.1 and 6.2 are computer-assisted interval-arithmetic proofs (not yet ported to Lean 4).
- `HGRInvariance.lean` constructs the joint and marginal expectations by finite recursion over bits. It derives the variance and covariance decompositions used in the HGR estimate. The input is a pair of policies giving the probability of zero at each prefix, over the file's `OrdRing`. Instantiation with the reals and conversion from an external probability measure to a policy remain outside this file. The sharp HGR factor does not change the certified union-closed constant.
- Closing the full gap from `0.38288525995` to Frankl's conjectured `1/2` remains open; the Universal Barrier Lemma shows any further advance past `0.3828852599667977965582...` must leave the `w_0 * Pi_0 + sum w_j * Pi_j` (`K_j = C_3` or `C_2`) class in Liu's Proposition 2.2.

## License

The repository code uses the [MIT License](LICENSE). The unmodified [two-fifths table](two_fifths_tables.json) by Yaoran Yang and Yutong Zhang is from [Hexagon 2612.01413v1](https://hexagonmath.org/2612.01413v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [V3 adaptation](resampling_v3.json) uses the same data license. See [V3](NEXT_STEP_RESULT_V3.md#data-credit-and-sha-256) for credit and changes.
