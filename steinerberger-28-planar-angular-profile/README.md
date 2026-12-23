# Planar angular convex variance profile

For every convex K of positive finite ambient Haar volume in a real
two-dimensional inner-product space, let B be the equal-volume closed
ball centered at the centroid. With V actual IID pair-distance variance
and δ=vol(B \\ K)/vol(B), the following actual inequalities are formalized:

    V(K)-V(B) ≥ 4 V(B) δ²,
    V(B) δ ≤ (1−δ) [V(K)-V(B)]  when δ ≥ 1/2.

The two separate endpoints are `actual_finrank_two_variance_deficit_four`
and `actual_finrank_two_variance_deficit_upper_half`. The unified endpoint
`ConvexDistancePolar.actual_finrank_two_variance_piecewise_angular_deficit`
in `PlanarConvexVariancePiecewiseProfile.lean` proves with one actual
centroid ball that δ<1 and

    V(K)-V(B) ≥ V(B) Ψ(δ),
    Ψ(δ) = 4δ² for δ≤1/2, and δ/(1−δ) for δ>1/2.

No artificial denominator hypothesis is imposed.

The first inequality is the angular Cauchy bound. The upper-half bound
uses two bins of the radial volume coordinate, with p the mass below its
mean and 1−p the mass above. Both missing and excess mean deviations
are equal. Conditional Cauchy–Schwarz gives variance at least the
squared deviation divided by p(1−p); p is at least the relative
missing amount δ. Thus when δ≥1/2, the upper-half lower profile is
δ/(1−δ). Actual polar mass and second-moment identities, native
cross-moment variance comparison, and affine/closure transport prove
the inequalities for arbitrary convex bodies. Neither variance
sharpness nor equality attainment in the convex class is asserted.

All new modules passed strict author Lean compilation and the endpoint
axioms are only propext, Classical.choice, and Quot.sound.
All four newly added modules were separately rebuilt in a fresh
source-first independent strict replay, using the exact source bytes
and no current author module caches. The 23 prior source hashes were
matched to previous independently audited planar/general dependencies.
The independently rebuilt unified final source has SHA256
3fc9e932914cb4523f075cd84dfa85c744dc22fb0113308f2394859ebc9886e1.
The audit checks the mathematics, the exact actual statement and the
three printed final checkpoints; all axioms are standard. This is
machine verification with separate AI-assisted review, not human peer
review. A full standalone fresh 27-module replay is provided below.

Run sh replay.sh with Lean 4.33.1 and the repository's fixed Mathlib
revision (or supply LEAN_DEP_PATH and LEAN_BIN). All 27 sources are
hashed and replayed topologically in a fresh directory.
