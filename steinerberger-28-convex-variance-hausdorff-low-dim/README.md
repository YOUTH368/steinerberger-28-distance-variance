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

## Global radius bound from actual pair-distance variance

For arbitrary positive finite-volume convex K in dimension d=2 or 3,
write B(a,r) for its equal-volume centroid ball, V_K,V_B for actual
pair-distance variances. Every x∈closure K and 0<t<1 satisfies

    V_B (1−t)^d t² ‖x−a‖² ≤ V_K [d/(d+2)] r².

An explicit consequence is

    V_B ‖x−a‖² ≤ 8 d² V_K [d/(d+2)] r².

There is no small-deficit or small-variance-gap assumption. These
are supporting global radius/coercivity inequalities and the
constant is not asserted to be optimal. The homothetic subbody
moment argument is elementary convex geometry; no isolated
geometric novelty is claimed.
Four unconditional actual native endpoints are in
[ConvexRadiusVarianceLowNative.lean](ConvexRadiusVarianceLowNative.lean),
exact SHA-256 7ebc1dc7cbcb017bb9e84c93cf21d8250443e1a7974afc2a78548e4b0f3f6367.
All four new modules passed strict author and independently fresh
exact-source replay, standard axioms only. Prior exact independently
checked geometry and low-dimensional comparison artifacts were reused;
the ordered complete source replay is supplied.

## Stronger local variance–Hausdorff exponent via weighted moment defect

For any positive finite-volume convex K in dimension d=2 or 3
with actual same-volume centroid ball B(a,r), set
H=HausdorffDist(closure K,B) and V_K,V_B for the actual variances.
Then

    (V_K−V_B)² < V_B² 64^(−(d+3))
        ⇒ V_B² (H/(32r))^(d+3) ≤ (V_K−V_B)².

This gives scale-free Hausdorff exponent 2/(d+3): 2/5 and 1/3
in dimensions two and three respectively. It improves the earlier
local exponent 1/(d+1) and uses a direct variance-gap trigger.
The four weighted geometry sources and the three new actual
cross-moment, generic variance criterion and native low-d wrapper
all passed strict author and independent exact-source replay,
standard axioms only. The native final source
[ConvexVarianceHausdorffMomentLowNative.lean](ConvexVarianceHausdorffMomentLowNative.lean)
has SHA-256 86cf29757066cbdd33e038c794c2c76bd6936e052e7ac1136bd96b0893fe2e6d.
Prior exact independently checked comparator artifacts were reused;
the complete ordered source replay is supplied. No formal sharpness
claim for this exponent or for the constants is made here.
