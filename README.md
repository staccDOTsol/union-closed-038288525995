> Support independent math & formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# union-closed-038288525995

Certified rational lower bound for Frankl's Union-Closed Sets Conjecture (1979):

$$c_{\mathrm{UC}} \ge \frac{7657705199}{20000000000} = 0.38288525995$$

Author: `@staccoverflow`

## Summary

1. **Strict rational improvement over Costa and Sadhu (Oct 2026, arXiv:2610.02295, Theorem 1.2):**
   - Previous rigorous bound: `c_UC >= 1914426274833989 / 5000000000000000 = 0.3828852549667978`.
   - This repository: `c_UC >= 7657705199 / 20000000000 = 0.38288525995`.
   - Improvement: `+24916011 / 5000000000000000 = +4.9832022e-9`.
   - Gap to the universal ceiling `b_c = 0.3828852599667977965582...`: `1.679779656e-11` (closes 99.66% of the remaining gap).
   - Parameters: `ell_1 = 3523403 / 5000000 = 0.7046806`, `m_1 = 12342294801 / 20000000000`, `alpha_1 = 1 / (2 m_1) + 1 / 10^11`, `beta_1 = 1 - alpha_1`.

2. **Stronger Universal Barrier Lemma (beyond Costa-Sadhu Theorem 7.1):**
   - Proves that NO convex combination `w_0 * Pi_0 + sum_{j>=1} w_j * Pi_j` of the independent protocol `Pi_0` with ANY conditionally i.i.d. protocols `Pi_j` (`K_j(mu) = C_3(mu)`) or symmetric-coupling protocols (`K_j(mu) = C_2(mu)`, e.g. Sawin's `Pi_max`) can beat `b_c = 0.3828852599667977965582...` in Liu's Proposition 2.2, even without replacing `H(Pi_j(0,0))` by a product `psi_j(x) psi_j(y)`.

## Contents

- `UnionClosedCore.lean` (`500L`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): **13/13 theorems depend on ZERO axioms** (not even `propext`, `Classical.choice`, or `Quot.sound`). Formalizes the full algebraic Universal Barrier Lemma (`C_3(P)` and `C_2(P)` couplings, three-point measure, independent protocol entropy, `w0 >= gamma/(2m)`, `m >= m_hat` scaled), plus exact pure-`Nat` proofs of `c1_strictly_beats_costa_sadhu` (`+24916011/5000000000000000`), `c1_parameters_valid`, and `b_c_upper_bound_exact` (9-term `atanh` at `x = 690908/1000000` proving `b_c < 38288526/100000000`).
- `HGRInvariance.lean` (`382L`, standalone zero-import Lean `4.37.1`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`): **6/6 headline theorems depend on ZERO axioms**. Formalizes the purely multiplicative `OrdRing` algebraic core of the HGR Maximal Correlation Invariance Theorem for sequential Liu Example 5 protocols (`Pi_{5, ell}`): `four_var_le_one`, `pi5_corr_bound`, zero-sqrt `R^2` Cauchy-Schwarz (`sq_add_le_prod_add`), one-step and `k`-step orthogonal-decomposition induction (`hgr_step_sq`, `hgr_seq_induction`), and exact pure-`Nat` parameter certificate `ell1_hgr_bound_exact` (`ell_1^2 / 4 < 1241437 / 10000000`).
- `certify_improved_bound.py`: 60-digit `mpmath.iv` interval-arithmetic + analytic tail verifier covering every pointwise and helper inequality (zero numerical-only gaps).
- `PROOF_AND_BARRIER.md`: complete statement and proof of the Universal Barrier Lemma plus summary of all certified inequalities and exploratory tests.
- `ASSUMPTIONS.md`: verified timeline of constants through December 2026 and exact statement of the ceilings.
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files.

## Reproducing the Certification

Requires Python 3 and `mpmath` (`pip install mpmath`).

```bash
# Lean 4.37.1 zero-import, zero-axiom Universal Barrier & ceiling proof
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false UnionClosedCore.lean

# Lean 4.37.1 zero-import, zero-axiom HGR Maximal Correlation Invariance proof
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false HGRInvariance.lean

# 60-digit mpmath.iv interval-arithmetic verifier (~10s)
python3 certify_improved_bound.py
```

Expected result: exit code `0` in ~10 seconds, ending with:

```text
ALL CHECKS PASSED: c_UC >= 7657705199/20000000000 = 0.382885259950000
```

## Scope Notes

- The proof relies on the analytic reduction in Costa and Sadhu (arXiv:2610.02295, Sections 2 and 6) combined with the complete 60-digit `mpmath.iv` + analytic tail verification in `certify_improved_bound.py`.
- The algebraic Universal Barrier Lemma (`C_3(P)` and `C_2(P)`), parameter improvement (`c_1 - c_0`), and ceiling bound (`b_c < 0.38288526`) are formalized in standalone zero-import, zero-axiom Lean `4.37.1` (`UnionClosedCore.lean`). The 60-digit `mpmath.iv` analytic tails for Lemmas 6.1 and 6.2 are computer-assisted interval-arithmetic proofs (not yet ported to Lean 4).
- `HGRInvariance.lean` formalizes the abstract `OrdRing` algebraic induction step (`hgr_step_sq` and `hgr_seq_induction` take the orthogonal decomposition hypotheses as inputs), the variance/correlation bounds, and the pure-`Nat` parameter certificate; the concrete probability space and conditional expectation `E[F * G]` for `Pi_{5, ell}` are not formalized inside that file.
- Closing the full gap from `0.38288525995` to Frankl's conjectured `1/2` remains open; the Universal Barrier Lemma shows any further advance past `0.3828852599667977965582...` must leave the `w_0 * Pi_0 + sum w_j * Pi_j` (`K_j = C_3` or `C_2`) class in Liu's Proposition 2.2.

## License

MIT License. See `LICENSE`.
