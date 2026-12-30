# Union-closed P0 verification

**Local gate passed.** `python3 -I -B ci/verify.py` exited 0 on arm64 macOS with Python 3.14.8 and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`). The V3 replay confirmed the table checks for **`c_UC ≥ 0.401110805350696172`** and excluded the next unit for this fixed table.

Local work on 2026-12-30 for `staccDOTsol/union-closed-038288525995`, based on `c18b36763fc76bf1c4c03aa5a66ee7f5f14aebb9` plus the existing V3 working tree. All three Lean sources, both input tables, the V3 report and its detached checksum retain their pre-backfill bytes. The script digests inside that report describe the earlier run. [SHA256SUMS.txt](SHA256SUMS.txt) identifies the current files.

## Lean coverage

Lean 4.37.1 ran with `-j2 -DautoImplicit=false -DwarningAsError=true`. The [source audit](audit_v2.py) queries the explicit declarations, including private helpers. The [compiled audit](ci/verify.py) imports fresh object files, enumerates each module's own declarations and runs `collectAxioms`. The [contract](ci/contract.json) records every compiled theorem name and exact dependency set, plus a digest of the sorted name and type strings for each module.

| Module | Named | Named with no axioms | Compiled | Compiled with no axioms | Only propext | All three |
|---|---:|---:|---:|---:|---:|---:|
| UnionClosedCore | 26 | 26 | 70 | 68 | 2 | 0 |
| HGRInvariance | 75 | 68 | 126 | 105 | 1 | 20 |
| EntropyEndpoint | 56 | 56 | 78 | 77 | 1 | 0 |
| **Total** | **157** | **150** | **274** | **250** | **4** | **20** |

The last two columns count compiled theorems. The four single-axiom entries are generated constructor injectivity equalities. The other nonempty sets contain exactly `propext`, `Classical.choice` and `Quot.sound`. The abbreviation `HGRInvariance.ratRing` has that same set and is checked separately. It is excluded from both theorem totals.

## Certificate replay

| Certificate | Observed coverage | Result |
|---|---|---|
| V3 | 19 bands, 134,412 corners, 179,102 record pairs, five classes per pair | `401110805350696172 / 10^18` passes. The next unit fails on this table. |
| V2 | 12 bands, 76,044 corners, 65,387 record pairs, five classes per pair | `400000994930761064 / 10^18` passes. |
| Original | 256 helper boxes, 242 boxes for each compact helper range, 400 Hessian boxes and 80 derivative bisections | The numerical conditions pass at `7657705199 / 20000000000`. |

The gate compares full stdout hashes and counts, requires empty stderr and checks the exit status of all four Python programs. The V3 verifier loads its sibling by file path under isolated Python. Both tables count the work performed. Floating-point trial proposals still require exact integer acceptance.

The kernel checks the original rational parameters against the replay, the shared HGR and entropy parameter, both resampling targets and shifts, and the V3 witness from the table. The witness uses band endpoints 535000 and 560000 in millionths, cell (23, 24), record 63, and the oriented nodes and columns at 24 and 23. The full table checks run in Python. The real-variable arguments, symmetry, interpolation and entropy reductions remain in the written proofs.

The original verifier now encloses both endpoint distances from each center, tests finite interval bounds before acceptance, and delegates only boxes contained in the exact rational square. Its 256 starting boxes and 1,589 splits account for 1,845 leaves. Of those, 1,521 have positive lower bounds, 26 lie in the convexity square and 298 are disjoint from the domain. The root search proposes a rational witness for an upper bound. The global barrier argument remains analytical. See [the original proof](PROOF_AND_BARRIER.md).

## Execution boundary

Both strict SHA-256 checks passed for 24 entries, including hidden workflow and funding files, all reports and the detached V3 checksum. Only the manifest itself and Git metadata are excluded. The run with a temporary hash-verified mpmath 1.3.0 wheel used 3,620,826 bytes of build files before cleanup. The highest sampled disk usage under the dedicated temporary directory was 3,556 KiB, below 30 MB. Cleanup left it empty.

The local workflow check parsed the YAML and executed the toolchain step with Lean 4.37.1 on PATH. It skipped apt-get. Separate failure checks rejected extra arguments, optimized execution of the assertion-based certificate, unlisted files, symlinks, missing, malformed and duplicate checksum entries, and a wrong file digest. Removing `propext` from the expected set for `HGRInvariance.ell₂_optimal` also failed the compiled audit.

The workflow uses a self-hosted runner, read-only contents and checkout without persisted credentials. No push, hosted run, runner provisioning or change to fork approval policy was performed. Runner isolation, approval for all external contributors and a successful Actions run with zero annotations remain unverified.
