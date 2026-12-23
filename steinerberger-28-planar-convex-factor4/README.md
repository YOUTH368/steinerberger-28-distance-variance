# Improved dimension-two convex distance-variance stability

Let E be a real inner-product space of dimension two, and K an arbitrary
convex subset of positive finite ambient Haar volume. Let B be the closed
equal-volume ball centered at the actual centroid of the normalized
ambient-volume law on K. Let V denote the actual IID pair-distance variance,
and δ = vol(B \\ K)/vol(B).

The strengthened variance stability estimate is

    V(K) - V(B) ≥ 4 V(B) δ².

This improves the earlier dimension-two variance lower bound with coefficient 2.
No separate measurability, radius, centroid, model, or conditional analytic
hypothesis on K is required. We do not claim that the factor four is optimal.

## Proof structure

The proof uses the existing actual unit-disk potential concavity and
unit-ball moment comparison. The stronger deficit comes from an angular
radial-volume argument available for star-shaped bodies, rather than
unrestricted two-shell exchange.

For a normalized star body in the unit disk, let ρ be its measurable angular
radial cutoff, σ the actual angular probability, g = ρ², and
v = E_σ[g] > 0. The equal-volume centered ball has squared radius v.
The normalized missing-volume fraction is

    δ = (v - E_σ[min(g,v)])/v.

The actual product law of angle and radius gives the normalized second
moments m_K = E_σ[g²]/(2v) and m_B = v/2. Jensen's inequality implies

    E_σ[g²] - v² ≥ (E_σ[|g-v|])²
                         = 4 (v - E_σ[min(g,v)])².

Consequently m_K - m_B ≥ 4 m_B δ². The already verified actual unit-ball
variance comparison gives V(B)m_K ≤ V(K)m_B, so the strengthened moment
deficit implies the variance deficit. Affine normalization preserves
the missing-volume fraction and scales variance by the squared length
factor. Convex closure agrees almost everywhere with K, making the
statement applicable without a separate measurability hypothesis.

## Exact Lean endpoint

`ConvexDistancePolar.actual_finrank_two_variance_deficit_four`
in `PlanarConvexVarianceDeficitFour.lean`, SHA-256

    468f06b582f9c709f94219563f86242d17df73eb9f15a70a8f75d1319e0b79c1

The companion theorem for closed bounded positive-volume convex bodies is
`closedConvex_planar_variance_deficit_four`.

## Verification scope

The four new source modules passed strict author Lean compilation and
independent source-first mathematical review. The independent reviewer then
rebuilt all four exact new source modules in one topological lane, using
Lean 4.33.1 with `-j1 -DElab.async=false -DwarningAsError=true`. All seven
printed checkpoints in the new modules report only propext, Classical.choice
and Quot.sound, including both the closed and arbitrary convex final
variance endpoints. The independent fresh new-module closure excluded the
current author-build directories. It reused the earlier independently
rebuilt exact dimension-two planar chain, the independently verified raw
profile and variance bridge, and exact older verified base dependencies.
This is an independent new-module closure replay, not a single cold-start
rebuild of all twenty-three historical dependencies. The clean twenty-three-
module replay script is included below. Machine verification and AI-assisted
source review are not human peer review.

## Clean replay

All twenty-three required local source files are included in the package.
The topologically ordered `CLOSURE_SHA256SUMS` lists them all. Pinned
toolchain: Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

From this directory:

```sh
lake update
lake exe cache get
sh replay.sh
```

Alternatively supply `LEAN_DEP_PATH` with the pinned Mathlib build
libraries and `LEAN_BIN` with the pinned Lean executable. The script checks
the source manifest and strictly builds all twenty-three modules from source
in a fresh temporary directory. This standalone closure should not be
imported together with the older BandBase or a separate convex-stability
package in a single Lean import, because some local declarations overlap.

The mathematical exposition is CC BY 4.0, Lean code is MIT, with
reused source attribution retained. AI assistance is disclosed in the
root repository README.
