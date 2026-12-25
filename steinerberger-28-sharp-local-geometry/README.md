<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Native sharp local-distance stability ingredients: normalization and inward caps

Related to Stefan Steinerberger, *Some Open Problems*, March 31, 2026, §28
(distance variance of independent uniform points in a prescribed-volume region).
This package develops actual ambient Haar geometry, rather than numerical
or abstract variance proxies.

## Actual affine volume/centroid normalization

In d≥2, for any bounded closed convex set K of positive Haar volume,
let B be the centered unit ball, V=Vol(B), and put
  v=Vol(K)/V−1, a=centroid(K), r=(1+v)^(1/d),
  L={x:a+r x∈K},
  g=V⁻¹(∫_K (‖x‖²−1) dx − ∫_B (‖x‖²−1) dx).
The native actual endpoint proves L closed, convex, bounded, equal-volume
with B and of centroid zero. If |v|≤1/2, its normalized uniform second
moment differs from the raw signed defect by at most

    | E_{μ_L} ‖X‖² − E_{μ_B} ‖X‖² − g |
      ≤ 8 v² + 16 |v| |g| + 2 ‖a‖².

For K contained in the centered ball of radius R the actual Hausdorff
change from K to L is bounded by 8R|v|+2‖a‖.
The [final native conditional limit theorem](SharpNormalizationNativeLimit.lean)
SHA-256 be8e810f1d7fc25114702ead3f7157b4c8be71c751ce35dcfd5e28f2bd3e82c8
proves that if an actual raw convex family has h=H(K,B)→0 positive,
A>2, |v|,‖a‖=O(h^(A−1)), |g|=O(h^A), and g/h^A→D, then its normalized
equal-volume centered bodies have H(L,B)/h→1 and actual moment
defect divided by H(L,B)^A tending to the same D. The theorem
does not construct an extremizing family or establish a variance coefficient.

## Exact inward-cap weighted Haar asymptotic

The [final actual ambient Haar theorem](InwardCapActualLimit.lean)
SHA-256 aeb09490757ee7887a958cd3d443335c63647c051bf01d763e5001821a96b8be
proves for any unit direction e and d≥2 that the normalized weighted
radial moment of the actual open cap {x∈B: <e,x> > 1−h}, divided by
h^((d+3)/2), tends as h→0+ to

    D_in = 2^((d+5)/2) ω_(d−1) / ((d+1)(d+3) ω_d).

Here ω_(d−1) is the actual volume of the unit ball in the orthogonal
complement of the span of e; ω_d is the actual ambient unit-ball volume.
For a convex competitor of equal unit-ball volume on the opposite side
of the cutting plane, its actual radial second-moment defect is at least
the full cap contribution, with no extra boundedness, closure or
measurability assumption (via closure). Exact transverse Haar integration,
orthogonal measure-preserving coordinates, axial scaling, and null
cutting hyperplane are included.

Neither inward-cap result nor the normalization result establishes the
full outward-apex variational bound, the sharp cone witness, or the
optimal local pair-distance variance coefficient.

## Exact verification

The 21-source closure contains six unchanged public prerequisites
from the all-dimensional package, commit 62781be12fe8fa88e9320595dfd0467f885ebf1d,
and fifteen new sources (nine normalization, six inward cap).
All fifteen new exact sources passed strict author compilation and
separate fresh independent source-first review and compilation, printing
only the three standard axioms. Independent new modules were freshly
rebuilt against isolated copies of exact prerequisite artifacts from
the prior cold public closure; no claim of an independent cold rebuild
of all 21 modules is made. The source checksums, strict replay script,
and both sets of logs are included. The raw moment and Hausdorff
normalization estimates and limiting coefficient transfer have been
reviewed against their actual geometric definitions and hypotheses.
No unproved analytic premise is hidden in the cap limit.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
After lake update and lake exe cache get, run sh replay.sh.
AI assistance was used; Lean MIT, proof prose CC BY 4.0. No priority claim.


## Uniform inward branch, outward slices and variance conversion

InwardCapUniformDirection proves the inward cap lower asymptotic uniformly over varying unit directions and competitors, by genuine isometry transport. InwardCapCoefficientGap proves the scalar candidate cone coefficient is strictly less than three quarters of the inward coefficient. OutwardCompactTopGraph constructs the attained concave physical top-fiber graph of an actual compact convex product body, with a sphere sandwich and uniform local profile bounds. OutwardTopSliceGeometry proves that each vertical segment between the sphere and the body lies in the symmetric difference and gives the scaled physical radial-defect integral lower bound; the integrated outward branch and sharp witness remain separate. SharpBallPotentialDerivative differentiates the actual unit-ball distance potential under the integral at a unit direction and proves the derivative nonnegative. SharpVarianceLocalNative proves a local actual variance-to-moment defect lower bound under explicit radial support and derivative hypotheses. The numerical closed formula for the derivative and full sharp variance coefficient are not yet formalized here.

Ten new exact modules passed strict author and separately compiled source-first root review using only the standard axioms; two unchanged exact public prerequisites (IsometryTransportCore and NegativeTypeVarianceNarrow) added from prior all-d closure. The fresh replay reused only exact prior prerequisite artifacts, no new author artifacts. Logs in review-extension/. No claim that this is a cold replay of every dependency. AI assisted research; no claim of priority.


## Actual Fubini lower and native leading-factor conversion

[OutwardProductDefectLower.lean](OutwardProductDefectLower.lean) integrates the actual physical slice lower over all horizontal directions using product Haar Fubini; horizontal dilation and angular scalar calibration still remain. [SharpVarianceLocalLeadingFactor.lean](SharpVarianceLocalLeadingFactor.lean) proves, for every d≥2 and every γ>0, all sufficiently Hausdorff-close actual centered closed bounded convex equal-volume K satisfy G≥0 and V(K)−V(B)≥(2−2 M_B I−γ)G, where G is actual radial moment defect, M_B the actual ball mean distance and I the explicit unit-ball potential boundary derivative integral. [SharpVarianceLocalHausdorff.lean](SharpVarianceLocalHausdorff.lean) removes the thin-annulus hypothesis by genuine Hausdorff separation. The numerical evaluation of I and sharp global coefficient/witness still remain. All three exact new source modules passed author and separate source-first strict replay with standard axioms; no independent cold full closure claim.


[OutwardAmbientMomentLower.lean](OutwardAmbientMomentLower.lean), SHA-256 f3001950b55b2e21d32eb19ec3c497904ef96d861f9ffd75bed3f8a86922cc20, proves the actual normalized ambient moment-defect lower bound in terms of the horizontal top-profile integral for a compact convex equal-volume competitor with a genuine outward apex and the stated ball sandwich. Actual Haar-preserving linear coordinates and exact weighted symmetric-difference identity included. Both new exact sources passed strict author and separate fresh review. Horizontal dilation/angular calibration and the sharp witness are not yet closed in Lean.


## R25 Sharp outward-apex radial moment lower and matching variance conversion

[OutwardActualSharpMomentLower.lean](OutwardActualSharpMomentLower.lean), SHA-256 745cd6efa4d2778f0497c0c54ceae757b256b55fac565d82574ea4426bab4e6a, proves the actual normalized radial defect G for d≥2 compact convex equal-volume K with ball sandwich B_(1−h)⊂K⊂B_(1+h), actual attaining outward apex (1+h)e, and 0<h≤1/64, obeys G/h^((d+3)/2)≥D*−h C(e), where D*=8(ω_(d−1)/ω_d)U^(d−1)/(d²(d+1)(d+3)), U²=2(d+2)/d, and C(e) is the explicit positive finite error constant. The actual Haar polar integration, horizontal scaling, and sharp concave-ray calibration have been formalized; no abstract profile condition remains. Full Hausdorff inward/outward case assembly and geometric matching witness remain separate.

[SharpVarianceWitnessLimitNative.lean](SharpVarianceWitnessLimitNative.lean), SHA-256 957f88dd28ea3b97d33f0069e8f4e8495d9170400f9ea03bfc0c2718b33c45fa, proves actual two-sided leading variance transfer: for a family of centered normalized convex competitors with positive Hausdorff distances H tending to zero, G/H^A→D, G=O(H^A), mismatch fraction Δ=O(H^(A−1)), A>2, and a uniform radius bound, the true variance quotient tends to (2−2 M_B I)D. I is the actual boundary derivative integral; no signed-kernel theorem assumed. The numerical evaluation of I and constructing the explicit sharp witness with the needed actual rates remain separate.

All twelve new modules passed author and fresh independent strict source-first compilation, with standard axioms only. One unchanged public scalar calibration source was independently recompiled as a prerequisite. See review-r25/ for exact logs. No claim of a fresh cold every-dependency replay. AI assistance used.


## Native all-convex local sharp candidate lower

[SharpAllConvexMomentLower.lean](SharpAllConvexMomentLower.lean) SHA-256 9f58273e1826f40b8b606eea181779d4bfef022fc249f96a926ec69f89eecfe7: for every d≥2 and ε>0, sufficiently small positive actual Hausdorff distance h of the closure of any convex equal-unit-ball-volume K implies G/h^((d+3)/2)≥D*−ε. No assumption of closure, boundedness, measurability, annulus, apex or analytic calibration. Exact Hausdorff annulus and inward/outward dichotomy, direction independence, inward strict gap, and outward calibrated lower are proved. This proves the candidate local leading moment coefficient as a uniform lower bound; matching actual geometric upper witness not yet established in this package. [SharpBoundaryDerivativeValue.lean](SharpBoundaryDerivativeValue.lean) proves I=(d+1)/(2d)P(e), where P(e) is actual ball distance potential at a boundary unit vector. The separate exact relation P(e) to M_B remains in progress. Five new modules independently and author strictly compiled, standard axioms only. Exact logs included; prior exact artifacts reused.


## Unconditional native local sharp-candidate variance lower

[SharpBoundaryMeanIdentity.lean](SharpBoundaryMeanIdentity.lean) SHA-256 222266e77a06a8f69fd88aab284a238d922e8c6e6ba2cc6834a53349b2d2a2db proves the exact derivative I=(d+1)(2d+1) M_B/(4d²) using actual Haar radial moments and a true radius-ordered pair integral. [SharpVarianceCoefficientExact.lean](SharpVarianceCoefficientExact.lean) proves positivity of the explicit variance conversion factor k=2[1−(d+1)(2d+1) M_B²/(4d²)] and numeric native conditional witness transfer. [SharpAllConvexVarianceLower.lean](SharpAllConvexVarianceLower.lean), SHA-256 7c0f420304344d60c3d362c6da9a9536f685660eda1156dcf344cfa72e9eae2c proves for any dimension d≥2 and loss ε>0, all sufficiently Hausdorff-close actual centroid-centered convex equal-unit-ball-volume competitors K have (V(K)−V(B))/h^((d+3)/2)≥k D*−ε, where h=H(closure K,B) and D* is the explicit coefficient in the moment theorem. No closedness, boundedness, measurability, derivative, annulus or analytic assumption. This establishes the full *lower* direction for the candidate optimal variance coefficient, not attainment: the matching explicit geometric witness is still required. All four newly added exact modules passed strict author and independent source-first replay with standard axioms only, using previously compiled exact prerequisite artifacts. AI assistance used.


## Constructive outward-cap witness geometry

[OutwardConeWitnessBody.lean](OutwardConeWitnessBody.lean) constructs the actual compact convex body as a convex hull of the ball and extrapolated axial point intersected with a concave cone hypograph. Under the explicit admissible slope/join hypotheses, actual inner top profile equals the prescribed affine radial cone. [OutwardConeWitnessRoot.lean](OutwardConeWitnessRoot.lean) proves eventual admissibility of the calibrated larger quadratic root and its rescaled limit U. [OutwardConeWitnessOuter.lean](OutwardConeWitnessOuter.lean) proves actual outer top and bottom sphere matching. Three exact source modules passed independent and author strict replay; actual volume and centroid normalization rates and radial moment asymptotic witness still need assembly. This is not yet the matching sharp upper variance theorem.


## Actual cone witness exact fibers and mismatch volume

[OutwardConeWitnessSlice.lean](OutwardConeWitnessSlice.lean) proves eventual calibrated compact convex witness geometric parameters and actual scaled slice error of order h uniformly in its varying inner disk. [OutwardConeWitnessFibers.lean](OutwardConeWitnessFibers.lean) proves full exact inner/outer vertical symmetric-difference fiber equivalence. [OutwardConeWitnessMismatch.lean](OutwardConeWitnessMismatch.lean) captures all mismatch in the explicit thin cylinder including the horizontal boundary. [OutwardConeWitnessVolume.lean](OutwardConeWitnessVolume.lean) SHA-256 3ce86b9a312e6935bd5cabc6a3af21c6c618428493cdf29f5ad51168f00ad7d3 proves actual Haar mismatch ≤(1+cT+T²)T^m ω_m h^(1+m/2), with transverse dimension m, i.e. order h^((d+1)/2). All four exact newly published modules passed author and separately compiled strict independent source-first review. Remaining: integrated radial polynomial leading coefficient, ambient transport and affine normalization, and application of explicit variance transfer. No claim of completed matching upper.


## R26 complete exact optimal local variance coefficient (both bounds)

**[SharpVarianceOptimalCoefficient.lean](SharpVarianceOptimalCoefficient.lean)** SHA-256 c91ee5287f6615fcde7f1ebe5dcb34b443a92ff8ee9910bb63073ffe89921fef proves, for every d≥2, arbitrary centered convex equal-unit-ball-volume body K, sufficiently small positive h=H(closure K,B), and any ε>0, the variance difference divided by h^((d+3)/2) is at least k D*−ε. It also constructs a family L(h) of actual closed bounded convex centered same-volume bodies such that H(L(h),B)/h→1 and the actual variance quotient at H(L(h),B) tends to kD*. With M the mean distance of two i.i.d. points in the unit ball, the exact optimal coefficient is kD*, k=2[1−(d+1)(2d+1)M²/(4d²)], D*= (ω_(d−1)/ω_d)·8 (sqrt(2(d+2)/d))^(d−1)/(d²(d+1)(d+3)). This proves the asymptotically optimal local coefficient, not a finite-distance minimizer or uniqueness among near-optimal shapes.

The actual raw cone integrated Haar weighted symmetric-difference limit is proved in [OutwardConeWitnessMomentLimit.lean](OutwardConeWitnessMomentLimit.lean), followed by reverse ambient isometry, actual volume and centroid mismatch, affine normalization preserving leading radial moment and own Hausdorff scale, and quantitative two-sided pair-variance conversion. [SharpCalibratedRawWitness.lean](SharpCalibratedRawWitness.lean) and [SharpRawWitnessVarianceTransfer.lean](SharpRawWitnessVarianceTransfer.lean) close all earlier witness hypotheses. Fourteen new source modules passed strict author and separate fresh source-first independent compilation (standard axioms only); four unchanged public prerequisite modules were matched byte-for-byte to previous all-dimensional published package and their exact prior compiled artifacts reused. Full 84-module exact import closure recorded in review-r26/, not a claim of fresh independent cold replay of all 84. All earlier partial status notes are historical; final actual sharp constant endpoint is unconditional. AI-assisted research, not peer review. No global-priority claim.


## All-scale optimal coefficient and exact local variational infimum

[SharpVarianceAllScaleOptimal.lean](SharpVarianceAllScaleOptimal.lean) SHA-256 69a96cf3931eda5d92390e037dbab267004c5a2a4727da4de67fcc65fc23d932 proves the full actual uniform lower and actual matching witness family for arbitrary positive radius r and arbitrary center (with the competitor having equal volume and that centroid). The dimensionless quotient is ((V(K)−V(B))/r²)/(H(closure K,B)/r)^((d+3)/2). Its exact optimal local coefficient is the same kD* as at unit scale. The theorem also proves the exact limit of the actual local variational infimum over all admissible bodies with 0<H/r≤ρ as ρ→0+. [SharpAllScaleEnvelope.lean](SharpAllScaleEnvelope.lean) proves the sets of actual dimensionless variational values coincide under affine normalization, so no assumption of exact height-parameter surjectivity is needed. [SharpEqualVolumeRadius.lean](SharpEqualVolumeRadius.lean) verifies the actual unique positive equal-volume ball radius. Eight new exact modules passed strict author and separate fresh source-first independent Lean replay, standard axioms only. Nine unchanged earlier public support modules byte-verified and exact prior compiled artifacts reused. 101-module exact closure recorded in review-r26/, not a separate fresh cold all-101 claim. This completes local sharpness at every volume and center, distinct from global unrestricted optimization.


[SharpCanonicalPositiveVolume.lean](SharpCanonicalPositiveVolume.lean) SHA-256 37b8ddd275bf0d45029a21823d4b9adb98c7b73ba79fdc49ca1456dda32beb36 proves the canonical actual positive-volume competitor theorem, with unique positive r=(Vol(K)/ω_d)^(1/d), actual true centroid and equal-volume ball, and strict positivity and axis independence of C_d. [SharpVarianceMaximalCoefficient.lean](SharpVarianceMaximalCoefficient.lean) SHA-256 cebc8604ff3572e5d56f19712ac5db854c8db6b9fb88b8957b20ba4cef1d31e9 proves for every r>0 and center that κ is a uniform asymptotic local lower coefficient iff κ≤C_d. Both exact modules passed author and independent strict Lean source-first compilation with standard axioms. The complete 103-source closure manifest is included; earlier public prerequisites reused, no cold full closure claim at this checkpoint.


**Full project-source cold replay now passed:** 103/103 freshly compiled project modules, 199.29 seconds, zero failed, 294 printed endpoint axiom sets standard only. No precompiled project oleans reused; pinned external Mathlib caches used. Source manifest unchanged after build. See [cold replay receipt](review-r26/cold-replay/README.md) and logs. This is in addition to the separate source-first independent new-module replays, not a claim of independent cold whole-closure verification.


## R27: asymptotic profile rigidity and universal radial costs (2026-12-24)

[SharpAsymptoticProfileRigidity.lean](SharpAsymptoticProfileRigidity.lean) proves that any actual asymptotically optimal convex family at unit volume and centroid zero, in every dimension d≥2, with positive Hausdorff height tending to zero and normalized variance deficit tending to the exact coefficient, eventually has no attaining inward support plane and has an attaining outward apex. For **every** choice of such unit axes (which may vary with the body), the rescaled upper graph on the fixed transverse disk of radius U=√(2(d+2)/d) converges in genuine Haar L² to the calibrated cone profile 1−c|y|, c=(1+U²/2)/U. The statement uses the closure of a convex set and allows arbitrary filter families. It does not assert uniqueness of the complete body at finite height or convergence outside the specified disk. SHA-256 206e314966edb0a2b448001988880a8c3b8a111beabd045fbeb0100f9e64d591.

[SharpRadialCostOptimal.lean](SharpRadialCostOptimal.lean) and [SharpRadialPowerOptimal.lean](SharpRadialPowerOptimal.lean) extend the same sharp local moment geometry to every continuous radial cost u differentiable at radius 1 with positive derivative l. The exact coefficient is (l/2)D_d for the deficit of the normalized integral of u(‖x‖) at Hausdorff height, exponent (d+3)/2; the lower bound holds for all equal-unit-ball-volume convex sets (no centroid assumption), and a single centered equal-volume family realizes the upper witness simultaneously for all such continuous differentiable costs, regardless of the derivative sign for the witness statement. In particular every real q>0 power moment has coefficient (q/2)D_d. The theorem is at unit volume scale; it is distinct from global distance-variance optimization. Final source SHA-256 864fa67baa579f167518a8ffd4d64cfad40da1ed29e2b7f301e30362e8db0452.

All 12 new modules compiled strictly by their authors and were independently replayed from exact source copies using the previously cold-compiled 103-module prefix; all printed axiom checkpoints contain only standard Lean axioms. See [R27 verification receipt](review-r27/README.md). This is not a new independent cold replay of the entire 115-module closure, nor human peer review.


### Uniform sharp profile rigidity and exact radial variational envelope

[SharpAsymptoticProfileUniform.lean](SharpAsymptoticProfileUniform.lean) strengthens the preceding actual L² theorem: the normalized upper graph converges **uniformly on the entire closed calibrated transverse disk**, including the boundary, for every varying selection of attaining outward axes. Uses the actual uniformly Lipschitz normalized profile on the disk and a quantitative L² lower bound from any point of large deviation. Exact SHA-256 e744a15dacbcdc58477b8122e31a4001595f4e62247bcf71cadeb1ee73af1f66.

[SharpRadialCostEnvelope.lean](SharpRadialCostEnvelope.lean) proves actual local radial-cost variational infimum convergence to (u'(1)/2)D_d for any competitor constraint containing all unit-admissible centered convex sets, hence both the unrestricted equal-volume convex class and the centered class. No surjectivity assumption on witness height. Exact SHA-256 7720e217e83b9a2cc5bb7076c477ad348f4e14bee504d39b2351f3d187bf0e76.

All five exact new sources freshly replayed independently, standard axioms only. The complete project source closure now contains 120 modules. [Verification receipt](review-r27/README.md).


### Complete local blow-up rigidity on every fixed compact transverse disk

[SharpAsymptoticFullProfile.lean](SharpAsymptoticFullProfile.lean) proves that every actual asymptotically optimal convex family has full normalized upper graph convergence **locally uniformly on every fixed bounded transverse disk**, not only the calibrated inner disk. For every selection of attaining outward axes, the limiting profile is the calibrated cone 1−c‖y‖ for ‖y‖≤U and the spherical paraboloid −‖y‖²/2 for ‖y‖≥U. The pieces meet continuously. This uses the actual moment-coefficient saturation, integrated outer-annulus residual, and a quantitative Lipschitz lower bound for the annulus. Equality of the whole body at a fixed finite Hausdorff height is not asserted. Exact SHA-256 f60a5e354d6d2fd7caef91195e5b6fe081d91b506dbd7e80de851320ccd36da9.

[SharpRealBallRadialMoment.lean](SharpRealBallRadialMoment.lean) verifies the classical unit-ball mean radial power d/(d+q) for d>0 and every real q>0, supporting the explicit radial-power corollary. This classical identity is not a new originality claim. Exact SHA-256 58d789d96cb61bacc486d4b51842ed31c9b28bac4afc2ec9cbf1db60fea39dc7.

Seven exact new modules passed independent delta replay, standard axioms only; cumulative R27 addition 24 modules, total 127 project modules. See [verification](review-r27/README.md).


[SharpFullProfileEndpoint.lean](SharpFullProfileEndpoint.lean) adds unconditional actual outward-axis selection, every fixed bounded disk, and exact cone/paraboloid matching at U. Source SHA-256 001c3f83c490057a3ea6279c4627343e57c9873aa5082e55fc01297defd5396e; strict independent delta PASS.


## R28 localized sharp moment bound

[OutwardAmbientLocalPatch.lean](OutwardAmbientLocalPatch.lean) proves an actual geometric localized lower bound: for any genuine attaining outward unit axis e of an admissible convex body at small positive Hausdorff height h, the weighted symmetric-difference moment restricted to the actual ambient ball of radius 4√h about e is at least (D_d−h E_d)h^((d+3)/2), after unit-volume normalization. This is actual Haar transport, not an abstract patch. Its preceding localized Fubini and product patch lemmas are included. Three exact modules independently strictly replayed from source, standard axioms only. The full angular diameter o(√h) theorem is separate and not yet included as independently verified here. [R28 replay](review-r28/README.md).


Three further exact independent strict modules: [OutwardDisjointPatchBudget.lean](OutwardDisjointPatchBudget.lean) proves actual radius-4√h patches of sufficiently separated attaining axes are disjoint, and their weighted moments together are bounded by the true full radial moment deficit; [OutwardAxisGeometry.lean](OutwardAxisGeometry.lean) and [OutwardSecondApexScalarGap.lean](OutwardSecondApexScalarGap.lean) establish actual scaled second-apex coordinates and a positive scalar deviation for intermediate axis separations. These are rigorous ingredients of the angular-diameter o(√h) theorem; the complete endpoint is not independently replayed yet. [R28 verification](review-r28/README.md).


## R29 complete apex-direction rigidity and localization

[SharpApexDirectionUniqueness.lean](SharpApexDirectionUniqueness.lean) now proves genuinely **uniform asymptotic angular uniqueness**: for every actual asymptotically optimal unit-volume centered convex family in dimension d≥2, with H>0 tending to zero and normalized variance deficit tending to the sharp coefficient, eventually every pair of genuinely attaining outward unit axes e,f satisfies ‖e−f‖<ε√H for every ε>0. Thus arbitrary choices of attaining axes have normalized separation tending to zero. This is not exact uniqueness at a fixed height, and not a whole-body classification. Exact SHA-256 0ddaf15357cd51e24d715e23e4a06ef771095b2afb835d99aed126886f33b80e.

[SharpApexMomentLocalization.lean](SharpApexMomentLocalization.lean) proves that for every choice of attaining axis in the same class the actual normalized weighted radial moment defect in the radius-4√H patch converges to the entire sharp moment coefficient D_d; the complement's normalized defect tends to zero. No extra moment-saturation assumption. Exact SHA-256 a65b437e7e0ea89a4084bdee320f37b97cc9f85c482ed976362ade71630fab10.

All ten R28 apex-chain modules (six earlier plus four final here) and the new localization module have strict author and independent exact-source replay, standard axioms only. The previous six independently checked sources are in review-r28; [R29 final receipt](review-r29/README.md) records the five new replays. This is a delta replay against the prior verified prefix, not a new cold replay of the entire project.


### Weak concentration of the actual weighted radial defect

[SharpAsymptoticDefectAtom.lean](SharpAsymptoticDefectAtom.lean) proves the normalized leading weighted radial-defect measure, namely |‖x‖²−1| on the symmetric difference divided by the unit-ball volume and h^((d+3)/2), is asymptotically the point mass D_d at an arbitrary moving genuinely attaining outward unit axis, uniformly against any family of real tests with common sup and Lipschitz bounds. [SharpContinuousDefectAtom.lean](SharpContinuousDefectAtom.lean) proves that if these axes converge to a, the actual weighted integrals tend to D_d f(a) for every fixed continuous real test f, even not globally bounded (support eventually in radius2). This is the actual weighted defect, not unweighted symmetric-difference or total variation convergence. All four exact new modules independently strictly verified, standard axioms only. [Replay](review-r29/README.md).


### Near-attaining outward axes

[SharpNearApexDirectionBound.lean](SharpNearApexDirectionBound.lean) first bounds all directions of actual points with outward radial height at least half the maximal height by 8√h from every genuine attaining axis, eventually along any sharp asymptotically optimal admissible family. [SharpNearApexDirectionUniqueness.lean](SharpNearApexDirectionUniqueness.lean) strengthens this: for arbitrary such filter-indexed families with h>0 tending to zero, a genuine attaining unit axis e and any actual point (1+h(1−debt))f with unit direction f and nonnegative debt tending to zero necessarily satisfy ‖e−f‖/√h→0. No separate localization or direction-separation hypothesis is imposed, and no finite-height unique-body conclusion is claimed. Eight modules independently strictly verified, all standard axioms only; [exact closure and replays](review-r30/README.md).

### Local radial-excess profile

[SharpAsymptoticRadialProfile.lean](SharpAsymptoticRadialProfile.lean) gives local uniform convergence of the signed squared-radius excess of the actual upper graph (with the genuine attaining axis) to the calibrated cone/paraboloid profile on every fixed rescaled disk, for arbitrary asymptotically optimal convex families in every d≥2. [CalibratedRadialLevel.lean](CalibratedRadialLevel.lean) determines the exact positive superlevel radius of the limiting scalar profile; this does not yet assert convergence of the actual global angular superlevel sets. Three exact Lean modules independently replayed strictly, [scope and evidence](review-r31-radial/README.md).

**Actual local positive radial level sets.** [SharpActualRadialTopGraph.lean](SharpActualRadialTopGraph.lean) proves authentic top graph points in the closure of each actual body on every fixed scaled disk, and uniform true ambient squared-radius excess convergence. [SharpActualRadialLevelShape.lean](SharpActualRadialLevelShape.lean) proves the local superlevel disk sandwich at any fixed threshold 0<τ<1, using radii a(τ+η) and a(τ−η) for positive η with both thresholds in (0,1). This is a local asymptotic sandwich, not exact finite-height circularity or a global angular superlevel theorem. Both source files independently strict Lean verified; [review](review-r31-actual-radial/README.md).

**Centrally symmetric convex bodies: doubled sharp local lower coefficient.** [SymmetricSharpVarianceLower.lean](SymmetricSharpVarianceLower.lean) proves an unconditional native uniform lower bound with leading candidate 2C_d for centrally symmetric admissible equal-volume centroid-centered convex bodies in all dimensions d≥2, with the same local exponent. The proof adds two antipodal disjoint outward patch budgets, or two excluded inward caps, then transfers the moment lower bound to the true distance variance. Three exact modules independently strict replayed; [scope](review-r31-symmetry-lower/README.md). A matching symmetric witness has a paper proof but its full sharp upper limit is not yet Lean verified; the present modules establish the lower coefficient only.

**Angular radius of high outward points.** [SharpNearRadialLevelAngularBound.lean](SharpNearRadialLevelAngularBound.lean) proves the actual asymptotic upper angular radius bound for thresholds τ≥1/2, using the genuine apex and the previously independently checked local radial profile. [SharpRadialLevelAngularLower.lean](SharpRadialLevelAngularLower.lean) obtains actual points reaching any fixed positive threshold τ<1 with the matching lower angular extent on the inner calibrated disk. For τ∈[1/2,1), these yield the matching limiting maximum angular radius at the paper level. There is no full angular upper theorem below half height or finite-height uniqueness claim. Both exact modules independently strict replayed, [verification](review-r32-angular/README.md).

**Complete symmetric sharp local coefficient, with matching normalized witness.** [SymmetricVarianceOptimalCoefficient.lean](SymmetricVarianceOptimalCoefficient.lean) establishes the uniform sharp lower bound in the centrally symmetric admissible convex class and constructs an actual centrally symmetric equal-volume centered matching family, for every dimension d≥2. The leading local distance-variance coefficient is exactly twice the unrestricted constant L_d at the same exponent (d+3)/2. The proof reflects the actual calibrated cone across the axial zero plane; the symmetric-difference volume and signed weighted moment double exactly, and centroid and volume normalization preserve central symmetry. The actual variance quotient converges to 2L_d. Nine exact source modules independently strictly verified. The conjunction of uniform lower bound and convergent matching witness gives the sharp local coefficient; no separate sInf endpoint or global finite-distance minimizer claim. [Verification](review-r32-symmetric-optimal/README.md).

**Literal sharp local infimum at arbitrary physical scale.** [SymmetricVarianceEnvelope.lean](SymmetricVarianceEnvelope.lean) proves the actual symmetric small-height infimum limit. [SymmetricAllScaleOptimal.lean](SymmetricAllScaleOptimal.lean) transfers it to any fixed center and positive radius with dimensionless Hausdorff deficiency: the actual infimum of the variance deficit quotient over 0<h≤ρ converges to 2L_d as ρ decreases to zero, with a uniform lower estimate and genuine symmetric matching family. This is the full sharp local coefficient theorem for the centrally symmetric convex class, not a global finite-height minimizer. Four new exact modules independently strict verified; [replay](review-r32-symmetry-all-scale/README.md).

**Canonical sharp symmetric coefficient and antipodal defect localization.** [SymmetricCanonicalOptimal.lean](SymmetricCanonicalOptimal.lean) characterizes the valid local lower coefficients by κ≤2L_d, including canonical centroid/equal-volume ball normalization. [SymmetricApexLocalization.lean](SymmetricApexLocalization.lean) establishes for genuine asymptotically sharp symmetric families actual attaining outward antipodal axes (eventually), with each radius-4√h patch carrying the entire corresponding leading weighted radial-defect mass D_d, and the remaining weighted defect tending to zero at the leading scale. This gives a native two-patch concentration statement without requiring a supplied asymptotic moment or chosen apex in the existence endpoint. No full two-tip profile or finite-height unique shape asserted. Six sources independently strictly verified; [replay](review-r32-symmetry-localization/README.md).


**Moving antipodal defect atoms and near-apex projective control.** [SymmetricDefectAtoms.lean](SymmetricDefectAtoms.lean) proves convergence of the normalized true weighted radial defect against uniformly bounded uniformly Lipschitz varying tests to two moving antipodal atoms of mass D_d each, at genuine attaining axes. [SymmetricNearApexDirections.lean](SymmetricNearApexDirections.lean) gives an eventual 8√h upper bound on projective chord distance from any genuine at-least-half-height radial point to an attaining axis pair. This is an O(√h) bound, not a claim of little-o or finite-height uniqueness. Three new exact sources independently strictly verified. [Verification](review-r33-symmetric-atoms/README.md).


**Actual symmetric two-tip profile rigidity.** [SymmetricAsymptoticFullUniform.lean](SymmetricAsymptoticFullUniform.lean) proves locally uniform convergence of the true top graph at either chosen attaining axis to the calibrated cone/paraboloid profile on every fixed transverse disk, using half of the actual centrally symmetric radial moment. [SymmetricActualRadialLevelShape.lean](SymmetricActualRadialLevelShape.lean) yields the true top-graph superlevel sandwich and [SymmetricAngularLower.lean](SymmetricAngularLower.lean) its projective angular lower bound. [SymmetricNearApexUniqueness.lean](SymmetricNearApexUniqueness.lean) proves that actual near-attaining directions with relative radial debt tending to zero have projective distance o(√h) from the chosen true antipodal pair. [SymmetricContinuousDefectAtoms.lean](SymmetricContinuousDefectAtoms.lean) gives the actual weighted defect atom limit for every continuous test when selected attaining axes converge. These are asymptotic rigidity theorems in the centrally symmetric class, not a finite-height classification or arbitrary-shape uniqueness. Twelve new exact modules independently strict verified; [verification](review-r33-symmetric-profile/README.md).


**Uniform projective uniqueness and actual all-positive-level angular limits.** [SymmetricUniformProjectiveUniqueness.lean](SymmetricUniformProjectiveUniqueness.lean) makes near-attaining axis uniqueness uniform and gives the actual attaining projective diameter o(√h). [PositiveRadialLevelAxisBound.lean](PositiveRadialLevelAxisBound.lean) localizes every fixed positive level using genuine radial points. [PositiveAngularUpper.lean](PositiveAngularUpper.lean) and [SymmetricAngularUpper.lean](SymmetricAngularUpper.lean) give the matching upper angular estimates for every fixed 0<τ<1, supplementing the previously established lower bounds for unrestricted one-tip and symmetric antipodal near-optimal families. These are max chordal radii at the √h scale, not an exact finite-h shape or full projected-set Hausdorff statement. Seven further exact modules independently strict replayed; the complete 19-source delta has a 170-source closure and 26 standard checkpoints. [Verification](review-r33-positive-level/README.md).


**True projected superlevel set rigidity.** [SymmetricProjectedDisk.lean](SymmetricProjectedDisk.lean) now gives Hausdorff convergence of the entire actual oriented-hemisphere transverse projection of genuine positive radial directions, scaled by h^(-1/2), to the calibrated closed disk, for every fixed 0<τ<1 in the centrally symmetric asymptotically optimal class. This is a full set convergence statement, not only its maximal radius; no simultaneous τ→0 or finite-h exact classification. Two new independent strict modules, [verification](review-r33-projected-disk/README.md).

[ProjectedDisk.lean](ProjectedDisk.lean) proves the matching full actual transverse projected-set Hausdorff convergence in the unrestricted asymptotically sharp class with a single attaining tip. Both classes now have calibrated disk convergence for every fixed 0<τ<1. The final independent geometry delta consists of 23 new exact modules, 174 recursive source files and 30 standard-axiom checkpoints. [Verification](review-r33-projected-disk/README.md).


**Genuine inward radial-deficiency localization and calibrated annular rigidity (R41).** For actual asymptotically optimal convex families with positive Hausdorff height h→0 and a genuine attaining outward axis, [NegativeRadialLevelAxisBound.lean](NegativeRadialLevelAxisBound.lean) and [SymmetricNegativeRadialLevelAxisBound.lean](SymmetricNegativeRadialLevelAxisBound.lean) prove that every direction f with a strictly missing radial point (1−τh)f, for fixed 0<τ≤1, lies within 10√h of the attaining axis or the attaining antipodal axes in the centrally symmetric class. [CalibratedNegativeDimension.lean](CalibratedNegativeDimension.lean) identifies the exact negative minimum of the limiting signed radial-excess profile as −1/[d(d+2)]. [SharpActualNegativeAnnulusHausdorff.lean](SharpActualNegativeAnnulusHausdorff.lean) and its [symmetric counterpart](SymmetricActualNegativeAnnulusHausdorff.lean) identify the actual negative top-graph level sets on every fixed transverse disk of radius at least the calibrated radius. [NegativeProjectedAnnulusActual.lean](NegativeProjectedAnnulusActual.lean) goes further: for each fixed 0<τ<1/[d(d+2)], the *entire true oriented-hemisphere projection of missing-ray directions*, scaled by h^(−1/2), converges in Hausdorff distance to the calibrated annulus with radii c±√(c²−2(1+τ)), where c=(1+T²/2)/T and T=√(2(d+2)/d). This holds for both unrestricted and centrally symmetric sharp classes in every d≥2. It is an asymptotic set-limit result, not a finite-height exact circularity, endpoint or global optimizer classification. All 22 exact new modules have independent strict source-first Lean replays, with 43 printed standard-axiom checkpoints. [Localization audit](review-r41-localization/AUDIT.md) · [Negative profile audit](review-r41-negative-profile/AUDIT.md) · [Actual projected annulus audit](review-r41-projected-annulus/AUDIT.md).


**Exact deepest inward defect and actual centered inradius (R41).** [SharpActualNegativeExtrema.lean](SharpActualNegativeExtrema.lean) and [SymmetricActualNegativeExtrema.lean](SymmetricActualNegativeExtrema.lean) show that on every fixed rescaled transverse disk containing the calibrated radius, the infimum of the genuine signed squared-radius excess tends to −D_d, with D_d=1/[d(d+2)]; any near-minimal sequence has transverse radius tending to c. The [unrestricted](SharpActualNegativeVertexSphere.lean) and [symmetric](SymmetricActualNegativeVertexSphere.lean) relaxed near-minimum sets contain the full model vertex sphere for the stated positive tolerances η and have Hausdorff distance at most 2√η; the literal zero-tolerance set is not asserted to be nonempty. [GlobalInwardDepthLimit.lean](GlobalInwardDepthLimit.lean) establishes the actual global supremal missing-ray fraction tends to D_d in both sharp classes. [CenteredInradiusDepthLimit.lean](CenteredInradiusDepthLimit.lean) proves that the true centered inradius r_c of the normalized convex body, defined by the supremum of all nonnegative radii of actual contained closed balls, satisfies (1−r_c)/h → D_d. This is a first-order asymptotic formula with the same inward coefficient in both classes despite their different sharp variance coefficients. No claim about an optimally moved center or finite-height equality. Twelve exact new modules were independently source-first replayed, with 31 standard-axiom checkpoints. [Extrema audit](review-r41-extrema/AUDIT.md) · [Global depth audit](review-r41-global-depth/AUDIT.md) · [Centered inradius audit](review-r41-centered-inradius/AUDIT.md).


**Near-deepest true missing rays and exact rescaled annular inclusions (R41).** [NearDeepestRayActual.lean](NearDeepestRayActual.lean) and [NearDeepestRaySymmetricUnoriented.lean](NearDeepestRaySymmetricUnoriented.lean) show that any eventual actual missing-ray sequence with variable relative threshold τ_i→D_d has rescaled transverse radius tending to the calibrated vertex c, with no preselected orientation in either sharp class. They do not assume finite-height deepest-ray attainment. [NegativeProjectedExactSandwichActual.lean](NegativeProjectedExactSandwichActual.lean) strengthens projected Hausdorff convergence to genuine two-sided set inclusions: for fixed η>0 and 0<τ−η<τ+η<D_d, the actual projected missing-ray set lies eventually between the annuli at levels τ+η and τ−η whose both radii are divided by s=1−τh. The inner inclusion uses an exact unit-ray parameterization, not merely an approximation of nearby directions. This gives an exact positive-margin sandwich in both sharp classes. It is not equality at η=0, a finite-height classification, or a claim of projected volume convergence. All six additional exact source modules independently strict replayed, nine standard-axiom checkpoints. [Near-deepest review](review-r41-near-deepest/AUDIT.md) · [Exact inclusion review](review-r41-exact-sandwich/README.md).


**Measurable actual negative angular projection, exact Haar-volume limit, and symmetric-difference convergence (R42).** [ProjectedNegativeMeasurable.lean](ProjectedNegativeMeasurable.lean) proves that the genuine projected missing-ray set is exactly the intersection of the closed scaled transverse disk and a continuous preimage of the closed body's complement, hence Borel. [ProjectedHemisphereHomeomorph.lean](ProjectedHemisphereHomeomorph.lean) and [ProjectedNegativeActualOpen.lean](ProjectedNegativeActualOpen.lean) give the exact hemisphere chart and eventual ambient openness for fixed positive level in the two sharp classes. [ActualNegativeProjectedHaarVolume.lean](ActualNegativeProjectedHaarVolume.lean) proves that its actual moving transverse Haar volume, divided by the actual unit-ball Haar volume, tends to b(τ)^(d−1)−a(τ)^(d−1), where a,b are the calibrated inner and outer radii, for every fixed 0<τ<D_d. [NegativeProjectedSymmDiffActual.lean](NegativeProjectedSymmDiffActual.lean) proves the normalized Haar measure of the full symmetric difference from the unscaled calibrated annulus tends to zero. This controls both missing and excess volume, rather than relying on Hausdorff convergence alone. Both results cover the unrestricted and centrally symmetric asymptotically sharp families with a genuine attaining outward axis. No spherical surface measure, finite-height exact equality, variable threshold, or free-center optimizer claim is made here. All 11 new exact modules independently strict source-replayed (26 printed standard-axiom checkpoints). [Measurability](review-r42-measurable/AUDIT.md) · [Openness](review-r42-open/AUDIT.md) · [Volume and symmetric-difference audit](review-r42-volume-symmdiff/AUDIT.md).


**Actual uniformly bounded Borel test integrals (R42).** [ActualNegativeProjectedTests.lean](ActualNegativeProjectedTests.lean) applies the exact measurable-set integral bound \(|\int_S f-\int_A f|≤M\mu(S\triangle A)\) to the genuine projected negative level and the calibrated annulus, normalized by the actual transverse Haar unit-ball measure. For both sharp classes, the difference tends to zero for every family of uniformly bounded measurable real tests on the corresponding moving transverse spaces. This compares integrals on the same space at each index; it does not assert weak convergence in an arbitrarily identified common space or conditional-probability normalization. Three exact new modules independently strict replayed, six standard-axiom checkpoints. [Verification](review-r42-bounded-tests/AUDIT.md).


**Actual radial moments, conditional distribution, and full solid angle (R42).** [ActualNegativeProjectedHaarPowerMoment.lean](ActualNegativeProjectedHaarPowerMoment.lean) establishes, for every fixed natural k, normalized actual radial power integrals tending to m/(m+k)·(b^(m+k)−a^(m+k)), m=d−1. [NegativeProjectedRadialCDF.lean](NegativeProjectedRadialCDF.lean) establishes the conditional radial distribution for fixed r≥0, with limit max(0,min(b,r)^m−a^m)/(b^m−a^m). [SolidAngleVolumeLimitActual.lean](SolidAngleVolumeLimitActual.lean) proves the oriented true unit-ball ray-cone Haar volume divided by (√h)^m times the transverse unit-ball volume tends to (b^m−a^m)/d. [SolidAngleProbabilityFraction.lean](SolidAngleProbabilityFraction.lean) proves the actual whole missing-ray unit-ball mass fraction, divided by (√h)^m, tends to ω_m/(dω_d)·(b^m−a^m), exactly doubled for centrally symmetric asymptotically sharp bodies. These are fixed-level results, with 0<τ<D_d; no assertion of equivalence to Hausdorff sphere area. Twenty new exact modules independently strict replayed (51 printed standard-axiom checkpoints).


**Canonical spherical probability and positive level disks (R42).** [CanonicalSphereLimitActual.lean](CanonicalSphereLimitActual.lean) establishes the same sharp whole missing-direction fraction limit for the normalized canonical Haar-induced sphere measure `Measure.toSphere`, with exact equality to the ambient unit-ball sector probability, including the symmetric factor two. This is the canonical measure, not a separate Hausdorff-area theorem. [PositiveProjectedHaarActual.lean](PositiveProjectedHaarActual.lean) proves that, for fixed 0<τ<1 and margins 0<τ−η<τ+η<1, the genuine oriented projected positive ray level is eventually sandwiched between closed disks of radii a(τ+η)/(1+τh) and a(τ−η)/(1+τh); normalized Haar measure tends to a(τ)^m, and the normalized absolute symmetric difference with the unscaled disk tends to zero. This covers both asymptotically sharp classes. The squeeze does not require measurability of the projected set; positive-level Borel measurability is not asserted by these modules. Seven new exact modules independently strict source-replayed (16 printed standard-axiom checkpoints).


**Positive-level Borel measurability (R42 final).** [PositiveProjectedMeasurable.lean](PositiveProjectedMeasurable.lean) independently proves the genuine positive projected set is the intersection of a closed scaled transverse disk and a continuous chart preimage of the body. If the body is closed and convex, contains zero, and the test radius and scale are positive, the projected set is closed and Borel; the actual unit-admissible closures satisfy the hypotheses when 0<h<1 and τ≥0. Together with the previous exact positive disk squeeze this gives true measurable positive-level Haar volume and symmetric-difference limits. One new exact module independently strict replayed, four standard-axiom checkpoints.


**Uniform quantitative rigidity of the actual local profile (R43).** [QuantitativeProfileResidual.lean](QuantitativeProfileResidual.lean) proves a finite-scale pointwise coercivity estimate on the entire calibrated transverse disk: the actual normalized residual dominates c_d·min(|profile discrepancy|,1)^(d+1), with an explicit positive dimension-dependent c_d. [QuantitativeVarianceProfile.lean](QuantitativeVarianceProfile.lean) transfers it to the actual unrestricted variance ratio, uniformly in the admissible body and attaining outward axis, at every sufficiently small h for each fixed conversion tolerance γ. The displayed budget is the ratio deficit plus γ times the sharp moment coefficient and the explicit O(h) error. It implies the uniform pointwise tolerance whenever the budget is below the explicit (d+1)-power threshold. The small-h cutoff still depends existentially on γ; this is not a fully explicit modulus in h and δ alone or a claim of sharpness of the coercivity coefficient. [UniformVarianceMomentConversion.lean](UniformVarianceMomentConversion.lean) verifies the general conversion without assuming an attaining outward direction. Three exact modules independently strict source-replayed, six standard-axiom checkpoints; 130-source exact closure.
