# Actual convex variance and Hausdorff stability, dimensions two and three

For convex K of positive finite Haar volume in a real inner-product space of dimension d=2 or 3, let B(a,r) be its equal-volume ball centered at the actual centroid. Let δ=Vol(B\K)/Vol B, H=hausdorffDist(closure K,B), and V be the variance of the distance between two independent Haar-uniform points. Then δ<1; the full angular power profile bound from the preceding work holds, and whenever δ<10^{-d},

V(K)−V(B) ≥ V(B) * (4(d+2)/d²) * (H/(10r))^{2d}.

The exact unconditional native theorems are `actual_finrank_two_variance_hausdorff` and `actual_finrank_three_variance_hausdorff` in `ConvexVarianceHausdorffLowDim.lean`, SHA-256 3c6e80d57e3fd1df50ade00f9271dc31e38b575c8e1fa3d849be34d48f0bc9df. They have no artificial measurability, closure or analytic comparison assumption. The centroid and radius are actual. The bound uses an elementary local Hausdorff-versus-missing-volume estimate, a type of geometric-distance comparison with prior convex-body literature (including Groemer and Schneider). We do not claim novelty for the isolated geometric estimate, or sharpness of constants/exponents for the true variance. The contribution considered here is the coupling to actual pair-distance variance. The deficit threshold and normalization are essential.

New geometry files construct inner missing and outer protrusion balls, compare actual Haar volume, derive a normalized two-sided sandwich and extend to arbitrary radius/center via affine volume preimages. The generic variance theorem uses the same centroid ball and the prior angular profile; the native wrappers discharge the actual analytic criterion from exact dimension-specific earlier results.

All six new sources passed strict author and independently fresh neutral Lean 4.33.1 replay with standard axioms only (propext, Classical.choice, Quot.sound). The four new actual Hausdorff geometry modules were independently rebuilt; the generic criterion coupling (SHA e45efd6e711504796d7dcd29919afb5383511407847821a100f94ac9a06899f8) and the native low-dimensional wrapper were also freshly independently rebuilt with those exact new modules and the previously independently verified angular and d2/d3 comparison modules. No new author import caches were reused. This is not a claim of a fresh cold build of all 38 sources; old modules are exact previously verified sources.

Mathlib pinned 0df444a360eaa60ab8c11dca51a86af692955474. Prepare with lake update and lake exe cache get; run ./replay.sh verifying exact closure and compiling in a fresh temporary directory.

## Improved local exponent and direct small-variance trigger

With the same actual centroid ball, H, δ and variance, let
C_d=4(d+2)/d². For d=2 and d=3 the following stronger local bounds hold:

    δ² < 64^{−(d+1)} ⇒ V(K)−V(B) ≥ V(B) C_d (H/(32r))^{d+1}.

The small variance excess itself can trigger the conclusion:

    V(K)−V(B) < V(B) C_d 64^{−(d+1)}
        ⇒ V(K)−V(B) ≥ V(B) C_d (H/(32r))^{d+1}.

The latter requires no separate deficit test. This improves the
earlier elementary exponent 2d to d+1 for sufficiently small excess,
without asserting an optimal variance exponent or constants.
The underlying Hausdorff-versus-volume geometric order has
prior literature; it is not presented as an original geometric theorem.

Four actual native endpoints (dimension 2/3, deficit/variance trigger)
are in [ConvexVarianceHausdorffCylinderLowDimWithSmallGap.lean](ConvexVarianceHausdorffCylinderLowDimWithSmallGap.lean),
exact SHA-256 0ecd044160ae0fe99874a36ab3a4633b3fed0954540cfefd2ff1d4177cf4ddee.
All new source modules passed strict author and separate independent
exact-source replay with standard axioms only, including the generic
variance criterion and small-gap trigger as well as both native wrappers.
Exact previously independently checked prerequisite artifacts were reused;
the complete source closure and cold rebuild instructions are supplied.
