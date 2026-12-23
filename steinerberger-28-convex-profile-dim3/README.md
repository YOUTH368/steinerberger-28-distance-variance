# Dimension-three convex distance-variance profile and quartic lower bound

Let E be a real inner-product space of dimension three. For an arbitrary
convex subset K of positive finite ambient Haar volume, let B be the closed
ball of equal volume centered at the centroid of the actual normalized
ambient-volume law on K. Let V denote the actual IID pair-distance variance,
and let δ = vol(B \\ K)/vol(B).

The full profile estimate is

    V(K) - V(B) ≥ V(B) P₃(δ),

    P₃(δ) = (1 + δ)^(5/3) + (1 - δ)^(5/3) - 2.

The same setup gives an explicit quartic lower bound

    V(K) - V(B) ≥ V(B) [(10/9)δ² + (10/243)δ⁴].

The scalar profile P₃(δ) strictly exceeds (10/9)δ² for 0 < δ ≤ 1.
The actual variance estimate above is a non-strict inequality. We do not
claim the quartic coefficient or full variance profile is optimal, nor that
the two-shell raw second-moment extremizer is a convex variance extremizer.
There are no additional measurability, model-choice, or conditional analytic
assumptions on K beyond the stated convexity and positive finite volume.

## Exact Lean endpoints

- `ConvexDistancePolar.actual_finrank_three_variance_profile_deficit` in
  `ConvexTwoShellVarianceProfileDimThreeActual.lean`, SHA-256
  `e02f1b839607503717639b4a615956dba82f426193a13d622dc5995a482009d7`.
- `ConvexDistancePolar.actual_finrank_three_variance_quartic_deficit`
  and `ConvexDistancePolar.twoShellProfile_dimThree_strictly_improves_quadratic`
  in `ConvexTwoShellVarianceProfileDimThreeQuartic.lean`, SHA-256
  `e367ae1be5947dfa4790760a4778d05f409b322accb1873608651b749a9d7c91`.

The proof combines exact raw second-moment two-shell exchange with the
actual unit-ball moment comparison. The concavity of the explicit
three-dimensional normalized ball potential is transferred by isometry
to arbitrary E, and the volume and moment comparison remains native in E.
The raw profile is then converted to a variance lower bound by the
cross-moment inequality. The quartic refinement is an exact scalar lower
bound for P₃. No numerical approximations enter either theorem.

## Verification scope

The two final source files passed strict author and independent Lean
compilation of these exact bytes using Lean 4.33.1 and the flags
`-j1 -DElab.async=false -DwarningAsError=true`. All four printed
checkpoints from the two final files report only `propext`,
`Classical.choice` and `Quot.sound`. Independent source-first review
checked the mathematical argument. The two new bridge modules were also
strictly and independently rebuilt from their exact sources; the final
independent compilation loaded those fresh bridge modules and the prior
independently verified raw/scalar and dimension-three comparison modules.
Current author-build directories for the new profile and dimension-two or
dimension-three narrow sources were excluded from the final independent
Lean search path. Exact prior base dependencies were reused.

This is an independently verified new profile chain and final endpoints,
not a single independent cold-start rebuild of all twenty historical
dependencies; a clean twenty-module replay is provided below.
This is machine verification and independent AI-assisted review, not human
peer review.

## Clean replay

All twenty local source modules needed by the endpoints are included with
a topologically ordered `CLOSURE_SHA256SUMS`. The pinned dependencies are
Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
sh replay.sh
```

Alternatively provide `LEAN_DEP_PATH` pointing to the pinned Mathlib and
dependency build libraries and `LEAN_BIN` pointing to the pinned Lean.
The script verifies the complete manifest, copies only sources to a fresh
temporary directory, and compiles each module in dependency order. It
prints the endpoint axiom checks. This package is standalone: do not import
the older BandBase or other convex-stability package with it in a single
Lean import closure, as unchanged local declaration names can overlap.

Mathematical exposition is CC BY 4.0, Lean code is MIT, with
unchanged reused source attribution retained. The root repository
README describes AI assistance.
