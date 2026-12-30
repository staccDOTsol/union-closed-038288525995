# Changelog

## 2026-12-30T21:40Z
- [V3](NEXT_STEP_RESULT_V3.md) raises the resampling bound to `c_UC ≥ 0.401110805350696172`. The new 19-band table passed 134,412 corner and 179,102 plane tests. A two-point forecast law bounds this method from above.
- Added 40 theorems with empty axiom sets to `EntropyEndpoint.lean`. Lean 4.37.1 checked all 157 theorems, 150 with empty axiom sets.

## 2026-12-30T21:20Z
- [V2](NEXT_STEP_RESULT_V2.md) reaches the product-entropy endpoint and gives a rational working parameter within a bound gap of `10^-40`.
- Checked the shifted Yang–Zhang resampling bound `c_UC ≥ 0.400000994930761064` using 76,044 corners and 65,387 supporting planes. The report separates the analytic argument and Python tests from the Lean results.
- Added the concrete rational HGR bound and every-depth sharpness. Lean 4.37.1 checked 117 theorems. Of these, 110 have empty axiom sets and seven use only the three standard axioms.

## 2026-12-30T21:02Z
- Proved the sequential HGR inequality from the four transition probabilities in `HGRInvariance.lean`. A one-bit fair sign attains the coefficient `ℓ²/4`. The bound on `c_UC` is unchanged.
- Replaced the simplifier in `mul_four_eq` with direct rewrites. Lean 4.37.1 reports zero axiom dependencies for every theorem in both Lean files (64 HGR and 26 core, including private helpers).

## 2026-12-30T01:17Z
- Add standalone zero-import, zero-axiom Lean `4.37.1` formalization `HGRInvariance.lean` (`382L`, `17,592B`, SHA-256 `00c91527e36837500a510bb39dd9f5c5b1a9e21c10bbffd222c7aefc633db301`, `6/6` headline theorems zero axioms).
- Changed files: `HGRInvariance.lean` (added), `README.md` (documented `HGRInvariance.lean`, compile command, and exact `OrdRing` scope note; preserved Line-1 Sponsors banner), `CHANGELOG.md`, `SHA256SUMS.txt` (all previously audited files untouched).
- Verification: double-PASS audited; `lean -DautoImplicit=false HGRInvariance.lean` exits `0` with `0` errors and `0` warnings; `SHA256SUMS.txt` recomputed and verified.

## 2026-12-29T15:25Z
- Add `.github/FUNDING.yml` (`github: [staccDOTsol]`) and top-of-README GitHub Sponsors link (one-time or monthly).
- Changed files: `.github/FUNDING.yml`, `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (audited proof/code files untouched).
- Verification: `SHA256SUMS.txt` recomputed and verified; `git status` clean.
