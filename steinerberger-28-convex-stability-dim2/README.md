# Dimension-two convex distance-variance stability

For a finite-dimensional real inner-product space E of dimension two and
an arbitrary convex subset K of positive finite ambient Haar volume, let B
be the closed ball of equal volume centered at the centroid of the actual
normalized ambient-volume law on K. Let V denote the actual IID pair-distance
variance and let δ = vol(B \\ K)/vol(B). The theorem proves

    2 V(B) δ² ≤ V(K) - V(B).

The Lean endpoint is
`ConvexDistancePolar.actual_finrank_two_variance_quadratic_deficit`
in `DimTwoActualPotentialFinalNarrow.lean`. There is no conditional
analytic comparison, model choice, or measurability hypothesis beyond the
stated convexity and positive finite volume. The constant is not asserted
to be optimal.

The proof shows monotonicity of sliding symmetric-interval integrals,
monotonicity of actual Haar disk convolution via Cartesian measure
preservation and Fubini, and concavity of a squared-radius profile when
its planar radial Laplacian is decreasing. The regularized norm Laplacian
and its convolution formula yield concavity of the regularized actual
uniform disk potential, and the square-root regularization error yields
concavity in the limit. The actual disk potential is transferred by
linear isometry to arbitrary E of real dimension two, and the
unit-ball comparison and raw two-shell moment exchange then give
the quantitative convex stability inequality in E.

All seven newly added source modules, including the complete actual
endpoint, passed strict author replay and a separate source-first
mathematical audit and independent topological rebuild on 2026-12-23.
The independent rebuild used
-j1 -DElab.async=false -DwarningAsError=true and excluded the current
author planar cache paths. Ten unchanged prior base and comparison
modules were reused after matching their source hashes to their earlier
verified exact versions. This is a fresh independent rebuild of the
whole new planar closure and exact final source, not a claim of a
single cold-start independent build of all historical modules.
The seven final printed checkpoints report only propext,
Classical.choice and Quot.sound. Exact final SHA-256:
8cea47c0943a30ade892129722ea5b35283166b65aa58d3250d7bca9c16a8412.

This is a machine verification and independent AI-assisted review, not
human peer review. The mathematical exposition is CC BY 4.0; Lean
sources are MIT, including the exact reused sources under their original
license and attribution. AI assistance is disclosed in the root README.

## Replay

Use Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, pinned in the included files.
Run `sh replay.sh` in a configured Mathlib environment (or explicitly
supply `LEAN_DEP_PATH` and `LEAN_BIN`). All seventeen local source
modules and hashes are replayed in topological order in a fresh
directory. The package uses narrow exact source modules, rather than
the full legacy BandBase import.
