# Explicit sharp distance-variance coefficients in dimensions 1–4

This supplements the [unified all-dimensional theorem](../steinerberger-28-unified/): the actual completed-measurable unit-volume sharp infimum in every real Euclidean ambient of rank 1 through 4 equals the following literal positive coefficient c_d:

| d | c_d |
|---|---|
| 1 | 1/18 |
| 2 | (1 − (128/(45π))²)/π |
| 3 | (174/1225)(3/(4π))^(2/3) |
| 4 | (4/3 − (16384/(4725π))²)√2/π |

The main declaration is `ShellCanonicalIso.completed_unitSharpCoefficient_dim_le_four` in `source/ExplicitLowCoefficients.lean`. It identifies the real value of the literal completed-Lebesgue unit-volume infimum; the previous unified theorem scales this to c_d·v^(2/d) for every positive finite physical volume. The new dimension-three module also identifies the literal open-connected-domain infimum, attained by the general domain theorem; the dimension-four module establishes the explicit all-volume completed-measurable value. The existing line/planar bridges are reused. No default-zero value outside ranks 1–4 is a claimed coefficient. The variance is of the actual distance between independent uniformly distributed points, not squared distance, and arbitrary completed-measurable competitors need not have finite second moments. The ball/equality classification itself is supplied by the exact native and unified theorems.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The three new sources UnitSharpFour, CompletedMainThree, ExplicitLowCoefficients each passed separate strict author and independent endpoint compilation at the exact source bytes, with 11 printed standard-axiom checkpoints in total. Final independent coefficient-table check at 2026-12-26 10:44:16 UTC; all three new author and fresh independent object hashes are byte-identical, and logs/exits match. The independent replay selected only independently verified predecessor objects (no author-only inherited proof artifacts); it is a staged endpoint compilation, not an additional full cold replay of the complete 51-source graph. Auxiliary historical exact UnitSharpIsometry, UnitSharpLine and CompletedMainPlanar sources and verified receipts are bundled for reproducibility; for UnitSharpIsometry the two recorded baseline/verified checkpoint matching artifacts are labeled as prior/verified, not asserted to be a newly performed pair of builds.

## Source-first replay

Six small local sources (three new and three auxiliary) are bundled; 45 exact prerequisite sources are selected from sibling steinerberger-28-unified, requiring only the low-dimensional source closure and common bridges. Source SHA-256 manifests pin every module. No compiled project objects are distributed. Prepare pinned dependencies in the unified sibling with `lake update` and `lake exe cache get` (or build dependencies if cache unavailable), then run `bash replay.sh` here (optional unified directory argument). The replay checks all nine exact external Git package revisions and tracked cleanliness, the Lean version, a fresh temporary 51-module topological build, exit0 for each module, and every expected axiom checkpoint's count/name/standard axioms. Run `bash replay.sh --dry-run` for all source and retained receipt checks without compilation. The source-only dry-run was tested; this newly packaged cold 51-source build has not separately been executed end-to-end.

Code MIT. Proof prose [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). AI assistance was used. This is a mathematical/formal verification record, not journal peer review or an assertion of discovery priority.
