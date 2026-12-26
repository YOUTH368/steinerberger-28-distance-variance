<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Full-interval stationary uniqueness in even dimensions 6–32

This source-only companion to [the unified distance-variance proof](../steinerberger-28-unified/) completes the additional stationary-point refinement begun in [the earlier even stationary package](../steinerberger-28-even-stationary-refinement/). It does not change the previously proved all-dimensional globally minimizing shape or sharp-value theorem.

For every even integer dimension d=6,8,…,32, in an actual real finite-dimensional inner-product ambient space E of rank d, the genuine infinite-series station function H_d (Lean: actualEvenStation d) has exactly one zero in the entire open interval 0<t<1. Here t is the normalized inner-to-outer radius ratio of the shell. The exact endpoint is

    VarianceShellSeries.actualEvenStation_full_root

in EvenFullStationRoot.lean.

## Actual geometric content

The earlier low-ratio certificates locate a unique positive root below the dimension-specific cutoff, including the extended interval [0,4/5] for d=6. The new strict derivative inequality proves that every actual shell window at or above the cutoff has positive geometric variance derivative. Consequently no additional stationary point occurs between the cutoff and 1.

The volume-window coordinate is u=t^d/(1-t^d), and both factors multiplying the respective derivatives in the chain-rule identity are positive when 0<t<1. In particular, the new actual bridge proves exact zero equivalence and sign-positive equivalence between H_d(t) and the derivative of the actual normalized-distance-variance function scalarShellVar E at u. This is not a statement merely about the finite polynomial approximation. The high-window cutoff has been proved without a remaining numerical comparison hypothesis, using the actual angular/mean derivative bounds and the previously certified finite rational/radial inequalities.

The main new modules are:
- EvenRatioWindowCalculus: inverse volume-window coordinate and positive derivative.
- EvenWindowStationBridge: actual shell-series equality and exact chain rule, zero/sign-positive equivalences.
- ThinActualSlope: actual geometric derivative criterion under explicit scalar product inequality.
- ThinEvenActualExclusionLite: unconditional positive derivative in the thin shell window above the exact cutoff, in even d=6–32.
- EvenFullStationRoot: exact thick-root uniqueness plus strict thin-window positivity, yielding the full-interval root theorem.

This package does not claim a simple/nondegenerate root (nonzero derivative of H_d at its zero), a statement at the boundary t=0 or t=1, or a new stationary-point theorem for dimensions outside the stated even range. The existing global optimizer and sharp constant remain those of the separate unified problem solution.

## Exact verification

All five new sources have strict author and separate independent kernel replay receipts, with 17 printed standard-axiom checkpoints total. The actual independently rebuilt compiled-object hashes match the author output hashes; no project .olean files are included. The exact retained transitive source graph has 53 modules: 41 inherited from the already cold-replayed unified package, 7 from the earlier exact even stationary refinement, and 5 new modules included here. The 508 retained checkpoint reports comprise 442 standard-dependent and 66 axiom-free reports. All reported dependencies are contained in propext, Classical.choice, Quot.sound. The transitive graph retains the existing witness-generating unsafe elaborator tactic in EvenMiddleRaw.lean; its certificates are checked by Lean's kernel via decide +kernel, not trusted as external numerical decisions.

The previous unified 96-module project-source replay is documented in [the complete cold-replay evidence](../steinerberger-28-unified-cold-replay/). The newly assembled 53-source companion has a verified exact topological source/receipt dry-run; the packaging step itself has not executed a fresh complete 53-source cold run. This distinction is intentional.

## Replay

From a full checkout of this repository, prepare the pinned Lean 4.33.1 and Mathlib dependencies in the unified sibling, whose commit is 0df444a360eaa60ab8c11dca51a86af692955474:

    cd ../steinerberger-28-unified
    lake update
    lake exe cache get
    cd ../steinerberger-28-even-full-stationary
    bash replay.sh --dry-run
    set -o pipefail
    bash replay.sh 2>&1 | tee replay.log

For shell pipelines, enable set -o pipefail so that a failed Lean command is not hidden by tee. Optional arguments select paths to the unified and earlier stationary-refinement siblings. Exact inherited source hashes are pinned independently of branch name; public predecessor manifests were checked at repository revision 1c3905d4fbbf4c317d401c94160f437c5b252903.

The script verifies package/source/retained receipt hashes, module order and all 508 retained reports. Full replay additionally verifies all nine external dependency Git commits and tracked cleanliness, recompiles exact sources in a temporary single-worker project directory with warnings as errors and asynchronous elaboration disabled, and automatically checks every fresh compiler exit, expected axiom-report count/name and standard-axiom whitelist. It uses only scratch-built project objects and pinned external cache paths. External dependency caches are not reconstructed by the source-only dry-run; cache retrieval or dependency build must succeed before a full compiler replay.

Proof prose [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean code MIT. AI assistance was used. Independent kernel checking is not journal peer review or an assertion of mathematical priority.
