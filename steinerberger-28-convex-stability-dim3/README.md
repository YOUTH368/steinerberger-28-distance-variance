# Quantitative centroid-ball stability in dimension three

The actual endpoint [DimThreeActualFinalCombined.lean](DimThreeActualFinalCombined.lean)
states that for every finite-dimensional real inner-product space of
dimension exactly three and every positive finite-volume convex set K,
let a be its actual centroid and B the equal-volume closed ball centered
at a. With actual uniform IID distance variance V(S) and missing
fraction δ=Vol(B\K)/Vol(B), the theorem gives

    V(K)−V(B) ≥ (10/9) V(B) δ².

No separate Borel/measurability condition or analytic comparison
assumption is retained in the final theorem. This is a convex-class
stability statement and does not assert the optimality of the numerical
coefficient. The proof isolates the actual three-dimensional ball
distance potential, shows concavity as a function of squared radius,
and applies a strong variance/second-moment ratio comparison, radial
geometry, Haar exchange, affine normalization and actual isometry
transport. It covers all real three-dimensional inner-product spaces,
not only the convenient concrete coordinate model.

The separate narrow source closure reuses the exact existing source
files in the convex-optimality and convex-stability sibling directories
and checks all their hashes. It deliberately does not import the old
BandBase or d≥4 final integrated module, which define overlapping
declaration names; use this folder's standalone replay.

The mathematical exposition is CC BY 4.0; Lean sources are MIT;
the root README discloses AI assistance.

## Verification scope and replay

The full 15-module closure was strictly compiled on the author side.
The final two actual endpoints (exact SHA-256
`9c6cf6ecccde7cb286e79b56427bff732a88bd0e311b5f0f0ea8009af9ea16bd`)
were independently re-elaborated from identical source using
`-j1 -DElab.async=false -DwarningAsError=true`; both report only
propext, Classical.choice and Quot.sound. Independent source-first
review checked the complete mathematical argument.
The independent run also rebuilt the exact scaled potential, unit-ball
moment comparison and concrete specialization. It reused exact
author-built named dependencies for the remaining narrow negative-type,
criterion, conditional geometry and transport scopes after source review;
cold-start limits prevented a fresh independent build of every module
in this round. All 36 named declaration bodies in the narrow
negative-type extraction match the previously independently replayed
BandBase, and 21 of 25 named conditional geometry declarations match the
previous independently replayed convex-stability source. The included
pinned replay script permits a clean reconstruction of all 15 modules.
This is machine verification and independent AI-assisted review, not
human peer review.

### Subsequent independent replay (2026-12-23)

After the first release, the independent reviewer strictly re-elaborated
all nine new narrow modules from the exact published sources, including
the negative-type extraction, comparison criterion, conditional
geometry and isometry transport. The final two actual endpoints were
rechecked with all current author-build paths excluded. Six unchanged
exact dependencies from earlier verified packages were reused; this was
not a single cold-start build of the entire 15-module closure.
All checked axioms remained propext, Classical.choice and Quot.sound.
This additional replay strengthens the verification record without
changing any Lean source or theorem statement.
