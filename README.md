<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Steinerberger §28: sharp fixed-volume distance variance

The original problem in Stefan Steinerberger, [*Some Open Problems*, March 31, 2026, §28 “Geometric Probability,” printed p. 30](https://faculty.washington.edu/steinerb/openproblems.pdf#page=30), asks how to minimize the variance of the Euclidean distance between two independent uniform points in a region of prescribed volume. For every positive integer dimension d and every positive finite volume v, the minimum is attained and every minimizing region agrees with one fixed shape up to translation and sets of Lebesgue measure zero. The minimum has the scaling form `c_d v^(2/d)`. Borel competitors are unrestricted in shape or boundedness. A competitor with an infinite second moment of the pair distance has extended variance ∞.

| Dimensions | Unique optimal shape, up to translation and null sets | Exact Lean proof and sharp value |
| --- | --- | --- |
| 1 | Interval | [Line result](steinerberger-28-shell/#dimension-one-the-exact-minimum-and-all-optimizers); the minimum is `v^2/18`. |
| 2, 3, 4 | Solid ball | [Dimension 2](steinerberger-28-planar/), [dimension 3](steinerberger-28-dim3/), [dimension 4](steinerberger-28-dim4/); explicit elementary sharp coefficients. |
| 5–11 | Spherical shell with positive inner radius | [5](steinerberger-28-dim5-exact/), [6](steinerberger-28-dim6/), [7](steinerberger-28-dim7/), [8](steinerberger-28-dim8/), [9](steinerberger-28-dim9/), [10](steinerberger-28-dim10/), [11](steinerberger-28-dim11/); exact sharp values and certified inner-to-outer radius ratios. |
| 12–32 | Spherical shell with positive inner radius | [Odd 13–31](steinerberger-28-middle-odd/) and [even 10–32](steinerberger-28-middle-even/); exact sharp values and strict rational ratio brackets. |
| ≥33 | Spherical shell with positive inner radius | [Exact series](steinerberger-28-ge33-explicit/) and [canonical optimizer](steinerberger-28-ge33-canonical/); the exact sharp value is the actual convergent shell-variance series evaluated at its unique stationary ratio, with the volume factor. This is an implicit characterization, not a numerical interval or elementary formula for the radius. |

In particular, a hole becomes necessary in dimension 5. For d≥5 no optimizer has a convex representative, even after changes on null sets. **Unified Lean theorem.** The [all-dimensional source package](steinerberger-28-unified/) now assembles the exact native cases into a single unconditional theorem for every positive-dimensional real Euclidean ambient and every positive finite volume. It proves the actual completed-Lebesgue sharp infimum, strict positivity and scaling, complete equality classification and the attained infimum over open connected domains. The final module was strictly compiled by both the author and a separate reviewer against exact predecessor artifacts; all 95 predecessors have independently checked matching source and compiled-object digests. All 96 project source modules have now been rebuilt from exact sources in one isolated project directory with pinned external dependency caches and strict Lean checks. This complete dependency-checked replay was resumed over sequential and parallel disjoint lanes; it does not claim a fresh download and rebuild of external dependencies. All 740 printed axiom reports and all 96 compiled-object hashes passed verification. See the [full cold-replay evidence](steinerberger-28-unified-cold-replay/). The [explicit low-dimensional sharp coefficient table](steinerberger-28-explicit-low-coefficients/) now identifies the actual unit-volume completed-Lebesgue infimum for every rank 1–4 in one strict independently replayed theorem. The separately verified native packages below retain the high-dimensional scalar root characterizations. Each package documents the selected endpoint, its exact source hashes and strict replay command. The [common geometry package](steinerberger-28-shell-geometry/) separates the true angular and radial integration and stationarity reduction from dimension-specific root certificates.

## Relation to prior work

[Frank and Matzke](https://doi.org/10.1007/s00205-025-02084-1) solve an optimization problem for the same attractive–repulsive pair kernel over unconstrained probability measures, and derive the angular hypergeometric expression used here. This differs from fixed-volume optimization over uniform distributions on regions. Their results also imply a positive lower bound for each dimension and, with elementary one-dimensional comparison, the sharp interval result. [Bakó–Szabó and Fodor](https://doi.org/10.30757/ALEA.v23-21) compute the distance distribution in prescribed shells, rather than minimizing variance across all regions. The emphasis here is sharp fixed-volume classification and its formal verification. No priority claim is made.


[Antoine Lavault's preprint](https://hexagonmath.org/2612.04687v1) (December 20, 2026) independently establishes interval optimality, failure of the ball in dimensions at least five, local ball results and a fixed-radial-profile high-dimensional coefficient. Its abstract leaves unrestricted global ball optimality in dimensions 2–4, actual globally optimal annulus in finite d≥5, and necessity of nonconvex minimizers open. The all-dimensional global classification, uniqueness and sharp value here address those open conclusions. There is overlap in the interval and ball-failure results; no absolute priority is claimed.

Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean sources: MIT, with licenses in the proof packages. AI assistance was used.

## Further result: a strict gap for convex competitors

For each dimension `d ≥ 5` and prescribed positive finite volume, the infimum of the distance variance over measurable convex regions is strictly above the unrestricted minimum. The [Lean convex-gap proof and exact replay](steinerberger-28-convex-gap/) certify a uniform positive gap in each fixed dimension and volume for extended variance, including competitors with infinite second moments. They do not compute the gap or formalize the whole-sequence stability statement.

## Further result: the convex minimum is attained

For every positive finite prescribed volume and every positive dimension, a compact convex region attains the minimum of the same extended distance variance among measurable convex regions. The [Lean convex-attainment proof and exact replay](steinerberger-28-convex-attainment/) establish existence, not the shape or value of the convex optimum. Together with the separate gap for `d ≥ 5`, both minima are attained and the convex one is strictly larger.

## Quantitative interval stability

In dimension one, the excess over the sharp variance of an interval
controls both the mean absolute and mean squared displacement in the
explicit coupling to the same-mean interval. See the [strict Lean
rank-coupling proof](steinerberger-28-line-stability/).

## Local behavior at the ball

The [Lean annular local-optimality result](steinerberger-28-local-annulus/)
shows that in every positive dimension the uniform unit ball is strictly
optimal against distinct centered capped probability laws agreeing with it
off a sufficiently thin concentric annulus. It also proves a quantitative
lower bound by a positive multiple of the second radius-moment surplus.
This is not a global optimization result among convex sets. The separate
[boundary derivative and bulk identity](steinerberger-28-ball-boundary/)
are the geometric inputs.

The [strict Hausdorff-local theorem](steinerberger-28-hausdorff-local/)
extends the local result to compact convex sets of the same volume in
a Hausdorff neighborhood of a ball of any positive radius. Only translated
balls of the same radius attain equality there. This does not identify the global convex optimizer.

## High-dimensional angular estimate

The [angular asymptotics package](steinerberger-28-angular-asymptotics/)
certifies the first three even moments of the dot product of two independent
uniform directions and a two-term expansion with an explicit error bound for
the normalized angular variance factor. It is an ingredient of the shell
analysis, not a high-dimensional expansion of the optimized shell variance.

## Actual high-dimensional global optimization and rates

The [actual optimized shell variance expansion](steinerberger-28-angular-cubic-actual/README.md) proves the optimized asymptotic at any positive finite prescribed volume, with explicit second-order coefficient and a uniform error bound for all measurable competitors. The [final actual optimizer-rate theorem](steinerberger-28-angular-cubic-actual/ShellActualLinearRate.lean) further proves that eventual exact minimizing shell sequences have logarithmic and inner-volume parameter errors O(1/d), and that the actual inner/outer radius ratio equals 1−2r/d+O(d^-2), with r coth(r)=3/2. All final Lean endpoints have been independently strictly replayed. These rates do not assert finite-dimensional uniqueness beyond the separate uniqueness results.

The [actual third-order normalized mean and squared moments](steinerberger-28-angular-cubic-actual/ShellMeanThirdTaylor.lean) now have independently verified fourth-order errors away from the ball endpoint. The [optimizer transfer](steinerberger-28-angular-cubic-actual/ShellThirdOptimalBridge.lean) is conditional on an actual third-order compact variance expansion; the full globally optimized third-order value is not asserted by these ingredients alone.

The [actual unnormalized third-order variance](steinerberger-28-angular-cubic-actual/ShellActualThirdVarianceTaylor.lean) now has an independently verified fourth-order error on every positive compact shell parameter interval, with [exact root coefficient](steinerberger-28-angular-cubic-actual/ShellThirdRootCoefficient.lean). The **[final actual global third-order optimum](steinerberger-28-angular-cubic-actual/ShellThirdGlobalOptimal.lean)** now proves the attained unrestricted value with an explicit third coefficient and O(d^-4) normalized error uniform over prescribed positive finite volumes, among equal-volume Borel competitors.

The [conditional local optimizer displacement theorem](steinerberger-28-angular-cubic-actual/ShellShiftPerturbation.lean) sharpens the scalar minimizer transfer under a fourth-order residual Lipschitz hypothesis; the actual shell displacement is not yet certified by that theorem.

[Actual normalized squared-moment residual Lipschitz bound and stationary third-coefficient derivative](steinerberger-28-angular-cubic-actual/ShellShiftDerivativeComponents.lean) now provide further ingredients for the optimizer displacement; the mean-distance residual and actual final shift remain separate.

[Conditional uniform Lipschitz transfer for cubic expansions](steinerberger-28-angular-cubic-actual/ShellThirdLipschitzTransfer.lean) now independently verifies the polynomial residual control needed for the next optimizer displacement, conditional on the actual moment and radius estimates.

**[Actual optimal-shell next-order displacement and radius/volume limits](steinerberger-28-angular-cubic-actual/ShellActualOptimizerShift.lean)**: the [actual third residual Lipschitz bound](steinerberger-28-angular-cubic-actual/ShellActualThirdResidualLipschitz.lean) completes the previous conditional transfer; for every eventual exact minimizing-shell sequence, d(parameter(u_d)−r) has an exact limit, with [second-order inner/outer radius ratio and volume-parameter limits](steinerberger-28-angular-cubic-actual/ShellActualRadiusVolumeShift.lean). No separate existence/uniqueness assertion in these endpoints.

**[Actual solid-ball cubic variance and convexity gap](steinerberger-28-angular-cubic-actual/ShellBallGapThirdTaylor.lean)**: the [actual cubic moment and variance expansion](steinerberger-28-angular-cubic-actual/ShellGlobalThirdVariance.lean) includes u=0 and gives the exact third coefficient −313/64 for unit-ball variance. At the unit-ball volume the difference from the unrestricted infimum has sharp second and third coefficients with O(d⁻⁴) error; combine with the separately proved convex optimum for d≥4.

[Relative fourth-order optimizing gain](steinerberger-28-angular-cubic-actual/ShellActualOptimizerShift.lean): the actual variance of eventual exact minimizing shells relative to using the fixed limiting-volume parameter u* has a certified d⁻⁴ difference coefficient −B²/(2A). This is not an absolute fourth-order expansion.

## Convex-region research ingredients

[Actual direction–radius product law](steinerberger-28-convex-optimality/README.md): exact independently replayed Lean polar-law ingredient for the star-shaped/convex comparison. [Actual normalized closed star-body radius mixture](steinerberger-28-convex-optimality/StarBodyNormalized.lean) now also verifies the normalized product representation, inverse moment cap and second-moment factorization. [Actual squared-scale norm-product law](steinerberger-28-convex-optimality/StarBodySquaredScale.lean) further certifies a positive finite squared-scale law and real inverse moment cap. [Scaled inverse-moment inequality](steinerberger-28-convex-optimality/InverseMomentCap.lean) and [actual radial-law Fubini](steinerberger-28-convex-optimality/RadialLawFubini.lean) are also independently verified. [Canonical centered capped/dilated ball bridge](steinerberger-28-convex-optimality/CanonicalBallCapped.lean) is also independently verified against the original geometry definitions. [Finite-volume convex geometry transport](steinerberger-28-convex-optimality/ConvexLightTransport.lean) rigorously reduces all finite positive-volume convex regions to the centered-star comparison, and is conditional on that remaining comparison. [Radial potential comparison](steinerberger-28-convex-optimality/RadialPotentialComparison.lean) now supplies the strict and weak centered variance inequality conditional on the stated actual potential and negative-type hypotheses. [Actual centered-star geometry wired to the comparison interface](steinerberger-28-convex-optimality/ConvexActualWiringConditional.lean) verifies the complete geometric reduction and equal-volume rigidity conditional on the actual norm-law variance comparison and positive reference-ball variance. **[Unconditional global convex-class optimum in dimension at least four](steinerberger-28-convex-optimality/ConvexUnconditionalIntegrated.lean)**: among all positive finite-volume convex sets, the equal-volume ball centered at the centroid minimizes actual pair-distance variance, and equality forces equivalence to that ball up to a null set. The exact new theorem is d≥4 (see the separate low-dimensional unrestricted results). This is not a claim of optimality among nonconvex competitors.

## Source snapshot

Imported without changing the Lean sources from [the public staging revision](https://github.com/YOUTH368/wowii-solved-problems/tree/c2815cf8d0e56983de0e44f5ffafdc4e0b74037b). AI assistance is disclosed above.

[Signs of the high-dimensional optimizing-shell corrections](steinerberger-28-angular-cubic-actual/ShellActualShiftSign.lean) and [radius-ratio inequality](steinerberger-28-angular-cubic-actual/ShellActualRadiusShiftSign.lean): eventual strict side of approach to the limit and to the first-order radius prediction, independently Lean checked.

## Quantitative stability of the convex centroid ball

[Full unconditional actual IID pair-distance variance stability](steinerberger-28-convex-stability/ConvexVarianceStability.lean): for every finite positive-volume convex set in dimension d≥4, equal-volume centroid ball B, and missing fraction δ=|B\K|/|B|, the variance excess is at least 2(d+2)V(B)δ²/d². This includes arbitrary convex sets without an extra measurability assumption and is stronger than qualitative minimization. No optimality of the coefficient is asserted. [Exact replay and scope](steinerberger-28-convex-stability/README.md).

[Exact sharp radial second-moment deficit profile](steinerberger-28-convex-profile/README.md): full equal-volume two-shell exchange bound and attaining measurable witness for each missing fraction, all positive dimensions. This is not convex variance sharpness. Includes scalar quartic refinement.

[Actual quantitative centroid-ball stability in dimension three](steinerberger-28-convex-stability-dim3/README.md): for positive finite-volume convex K, V(K)−V(B)≥(10/9)V(B)δ², without extra measurable-set or analytic-comparison hypotheses. Standalone narrow replay.

[Actual planar angular convex variance profile](steinerberger-28-planar-angular-profile/README.md):
for every finite positive-volume convex planar set K, with equal-volume
centroid ball B and missing fraction δ, δ<1 and the variance excess is
at least V(B) times 4δ² for δ≤1/2, or δ/(1−δ) for δ>1/2.
All four new source modules independently strictly replayed. The
profile is not asserted sharp in the convex class.

[Complete fourth-order abstract angular–radial model](steinerberger-28-abstract-quartic-model/README.md):
strict independent verification of the fourth-order mean, second
moment, normalized variance and radius-rescaled variance polynomials
with explicit fifth-order residuals, under the stated exact angular
moments, factorial radial moments and integrability hypotheses.
Includes the fixed-root coefficient and scalar radial laws through
the solid-ball endpoint. Actual geometric identification of this
full fourth-order kernel law remains separate; the absolute fourth
coefficient of the actual global optimum is not asserted by this
package.

[Actual fourth-order shell mean-distance expansion](steinerberger-28-actual-quartic-mean/README.md):
for the genuine uniform Euclidean shell (including the solid
ball endpoint), in every dimension d≥3, the normalized mean
E‖X−Y‖/(√2 R) has the complete quartic polynomial and uniform
absolute residual at most 1,891,960/d⁵. This includes the
actual tenth angular moment and the actual angular-radial law
identification with the abstract mean model. Author and
separate independent exact strict replays pass. This theorem
does not by itself give the actual full variance fourth-order
expansion or the absolute global optimum coefficient.

[Stronger actual three-dimensional angular convex variance profile](steinerberger-28-convex-angular-profile-dim3/README.md):
for arbitrary finite positive-volume convex K and its equal-volume
centroid ball B, δ<1 and the variance deficit is at least
V(B) times the larger of 20δ²/9 and (1−δ)^(−2/3)−1
when δ≥3/5 (otherwise use the quadratic term). Includes the
actual all-dimensional normalized star-body second moment
profile and general convex variance transport conditional on
the unit-ball comparison criterion. No sharpness claim, no
new unconditional high-dimensional variance wrapper claimed here.

[Actual higher-dimensional angular convex variance stability](steinerberger-28-convex-angular-profile-high-dim/README.md):
for every d≥4 and arbitrary positive finite-volume convex K,
the actual equal-volume centroid ball B has missing fraction
δ<1 and the variance gap satisfies the angular profile with
quadratic coefficient 4(d+2)/d², and additionally
(1−δ)^(−2/d)−1 for δ≥d/(d+2), both multiplied by V(B).
The native high-dimensional endpoint discharges the comparison
criterion and passes independent exact strict replay. Together
with the separately verified planar and 3D endpoints, this
gives the strengthened convex lower bound in every d≥2.
No sharpness claim and no change to the unrestricted nonconvex
shell optimization statement.

[Fourth-order scalar limit and rigorous root enclosures](steinerberger-28-quartic-scalar-limits/README.md):
integer-dimensional transfer of a fifth-order remainder to a
fourth-order coefficient, eventual compact scale conditions,
and combination with an independently proved optimizing gain.
Also rigorous rational intervals for the positive scalar root
and its logarithmic term. These are pure supporting results,
not an actual whole-shell fourth-order or global optimum theorem.

[Actual Hausdorff versus volume-deficit geometry](steinerberger-28-convex-hausdorff-geometry-absolute/README.md):
for a closed convex equal-volume body and ball of radius r in
positive dimension d, missing fraction δ<10^(-d) implies actual
Hausdorff distance H≤10r δ^(1/d). Exact independently verified.
This elementary geometric ingredient is not asserted sharp or novel;
the actual variance application requires the separate coupling.

**[Actual geometric fourth-order shell variance expansion](steinerberger-28-actual-quartic-variance/README.md)**:
the full normalized actual variance for d≥3, all u≥0 including
the solid ball, has the explicit fourth-order polynomial with
uniform fifth-order residual. The actual unnormalized variance
on compact logarithmic parameter ranges also has the exact
fourth polynomial and explicit fifth-order remainder. Both final
variance endpoints were strictly independently replayed on
the exact source and printed only standard axioms. A separately
imported squared-moment helper has author strict verification
but not a fresh independent replay; the direct actual variance
proof identifies the squared moment inline. See the package
verification scope. The absolute globally optimized fourth
coefficient remains a separate limit theorem.

[Rigorously enclosed scalar coefficient expressions](steinerberger-28-quartic-coefficient-interval/README.md):
at the positive solution of r coth(r)=3/2, the explicit scalar
expressions for the second, third, and proposed optimized
fourth coefficients lie in (0.135,0.139), (−0.912,−0.895),
and (−1.43,−1.34), respectively. These are rigorous intervals
for closed scalar formulas, not a verification of the actual
absolute global fourth-order limit.

[Actual convex variance and Hausdorff stability in dimensions two
and three](steinerberger-28-convex-variance-hausdorff-low-dim/README.md):
for finite positive-volume convex K, actual equal-volume
centroid ball B of radius r, and missing fraction δ<10^(−d),
the variance gap is at least V(B)·4(d+2)/d²·(H/(10r))^(2d),
where H is the Hausdorff distance of closure K from B. Native
d=2 and d=3 endpoints independently strictly verified.
The new result is the coupling to actual variance, not a
sharpness or novelty claim for the underlying elementary
geometric distance estimate.

[Sharper actual convex Hausdorff geometry](steinerberger-28-convex-hausdorff-cylinder-absolute/README.md):
for a closed convex set and any equal-volume ball B(a,r), with
relative missing volume δ and Hausdorff distance H, sufficiently
small δ implies H≤32r δ^(2/(d+1)). Actual Haar cylinder argument,
arbitrary center and scale. This is a supporting geometric estimate,
not a claim of novelty or optimality of the classical geometric order.

[Improved actual low-dimensional local Hausdorff variance stability](steinerberger-28-convex-variance-hausdorff-low-dim/README.md):
in d=2,3, sufficiently small variance excess forces the Hausdorff error
to have a power bound of exponent 1/(d+1), improving the previous
elementary exponent 1/(2d). Actual same-volume centroid ball, explicit
deficit and directly variance-based triggers. Both native dimensions
are independently strict Lean verified; no isolated geometry novelty claim.

[Certified limiting inner-volume parameter](steinerberger-28-quartic-volume-root-interval/README.md):
at the positive scalar root r coth r=3/2,
u*=(3/2−r)/(2r) and 0.08234<u*<0.08239.
Both exact scalar conclusions independently Lean checked.

**[Actual fourth-order minimizing-shell variance asymptotic](steinerberger-28-actual-absolute-quartic/README.md)**:
the actual second moment and actual distance variance expansions
through fourth order, and the absolute fourth-order coefficient
for every eventually minimizing actual shell sequence, are now
jointly Lean verified and independently exactly replayed using
only standard axioms. The optimized coefficient is C4−B²/(2A),
with a separate certified interval (−1.43,−1.34).
The joined source eliminates the prior author-only S4 split import.
The direct arbitrary-volume global Borel infimum wrapper remains
separate; distinguish this exact shell sequence limit from that
additional formal endpoint.

[Global convex centroid-radius control](steinerberger-28-convex-radius-moment/README.md):
a homothetic subbody and its actual Haar centroid give
(1−t)^d t² ‖x−a‖²≤m for every x∈K, 0<t<1, where m is
the centered second moment; hence ‖x−a‖²≤8d²m.
No small-deficit condition; the isolated geometric estimate is
supporting material, not a novelty or optimality claim.

[Actual low-dimensional global variance-radius bound](steinerberger-28-convex-variance-hausdorff-low-dim/README.md):
in d=2,3, no small-deficit condition is needed for the
multiplicative centered radius estimate
V(B) ‖x−a‖² ≤ 8d² V(K) [d/(d+2)]r².
Exact native endpoints independently verified. Supporting
geometry and constants are not claimed optimal.

[Sharper actual local Hausdorff control by centered second-moment defect](steinerberger-28-convex-hausdorff-moment-absolute/README.md):
for a same-volume ball B(a,r) and closed convex K, put
G=(m_K−m_B)/r² and H=d_H(K,B). Under the stated small squared
moment-defect threshold, (H/(32r))^(d+3)≤G². This uses
weighted inner/excess cylinders. Arbitrary center and scale,
actual Haar moments, full strict independent verification. This
is a geometric moment estimate; the new stronger pair-distance
variance coupling is not yet independently verified.

**[Sharper actual local Hausdorff variance exponent in d=2 and 3](steinerberger-28-convex-variance-hausdorff-low-dim/ConvexVarianceHausdorffMomentLowNative.lean)**:
with same-volume actual centroid ball and direct small variance
gap trigger, H/r is controlled by relative variance excess to
the power 2/(d+3), improving the earlier exponent 1/(d+1).
Both native dimensions passed independent exact-source Lean
verification. Sharpness of the exponent is a separate task.

**[Actual attained normalized global minimum, absolute fourth-order coefficient](steinerberger-28-global-shell-inf-quartic/README.md)**:
the actual normalized global shell infimum (equal to the
same-volume Borel optimum by the previous actual attainment theorem
in d≥5) has a fourth-order asymptotic coefficient after subtracting
the explicit first three terms. The exact theorem is no longer
restricted to an externally supplied minimizing sequence. Separate
source-first exact independent Lean replay passed with the
standard axioms; the direct arbitrary-volume remainder wrapper
remains separate.

[Actual annulus perturbation upper bound for pair-distance variance](steinerberger-28-annulus-variance-upper/README.md):
under the stated centered equal-volume annulus sandwich and
δ≤h/4, the actual variance excess is bounded in absolute value
by 56hδ. This verified estimate supports the symmetric cap-shaving
sharpness construction for the Hausdorff exponent; the complete
cap witness remains separate.

**[Actual convex cap-shaving sharpness witness](steinerberger-28-cap-shaving-sharpness-witness/README.md)**:
for every d≥2 and sufficiently small h>0, a same-volume centered
closed convex body has H∈[h/2,h] and squared actual variance gap
≤12544·8^(d−1)h^(d+3). All eight new exact sources independently
strict checked. This rules out improved local Hausdorff exponent
above 2/(d+3) by the paper deduction; it matches the verified
native stability inequality in d=2,3. No optimal constant claim.

[Direct Lean impossibility of a better local Hausdorff exponent](steinerberger-28-cap-shaving-sharpness-witness/CapShavingExponentOptimal.lean):
for every 0<p<d+3 and c,η>0 there are actual convex same-volume
zero-centroid witnesses with 0<H<η, G²<η and G²<cH^p. Dual
strict exact-source verification; no optimal prefactor claim.

[Pure fifth-order angular estimate and coefficient algebra](steinerberger-28-fifth-order-ingredients/README.md):
abstract symmetric moment-law remainder through degree ten, Homogeneous
fifth kernel and exact fixed-shell coefficient algebra, both strict
independently replayed. No actual fifth-order radial, mean-distance,
variance or optimizing-shell asymptotic is yet claimed.


**[Sharp scalar cone-profile calibration](steinerberger-28-sharp-cone-calibration/README.md)**:
for every nonnegative integer k and continuous concave normalized real profile,
Lean verifies the exact weighted quadratic lower bound and affine attainment,
as well as a separate generic weighted L² remainder. Both standalone exact
sources passed strict author and independent replay with standard axioms.
This is an analytic ingredient for the sharp local Hausdorff coefficient;
the full geometric coefficient theorem remains separate.


**[Uniform actual convex Hausdorff variance stability for all d≥2](steinerberger-28-convex-variance-hausdorff-moment-all-dim-unified/README.md)**:
for any positive finite-volume convex K and its actual same-volume centroid ball B,
the stated small variance-gap threshold yields H/r ≤ 32 (|V(K)−V(B)|/V(B))^(2/(d+3)).
The native endpoint has no analytic criterion assumptions. All 41 prerequisites and
new modules passed strict author replay; the three new exact sources passed
independent fresh replay using exact prerequisite artifacts. Together with the
separately verified cap witness, this gives the optimal local exponent in all d≥2,
not an optimal leading coefficient or a global bound without the threshold.


[Sharp scalar profile rigidity](steinerberger-28-sharp-cone-calibration/ConeCalibrationProfileRigidity.lean):
exact weighted quadratic excess controls squared profile deviation and the
attaining affine profile is unique on the closed unit interval. Strict
independent exact-source replay passed with standard axioms. This is the
scalar component of, not the final proof of, the geometric local coefficient.


**[Native sharp local geometry: inward cap and affine normalization](steinerberger-28-sharp-local-geometry/README.md)**:
exact actual ambient Haar radial-defect asymptotic for an inward cap with
coefficient 2^((d+5)/2)ω_(d−1)/((d+1)(d+3)ω_d), and the matching
moment-defect lower bound for any equal-volume convex competitor cut by
the opposite halfspace. Also genuine equal-volume centroid normalization,
quadratic moment error, actual Hausdorff control and preservation of the
raw leading radial coefficient under explicitly stated asymptotic witness
conditions. Fifteen new modules passed strict author and independent exact
replay. The outward-apex sharp witness and optimal actual variance
coefficient remain separate tasks.


[Uniform inward branch and actual outward slices](steinerberger-28-sharp-local-geometry/README.md):
the inward geometric lower is uniform over directions; the candidate scalar cone coefficient is strictly below the inward coefficient. New actual compact convex top-fiber geometry, physical slice lower, and derivative existence for the actual ball distance potential also independently strict Lean verified. Full outward integrated optimization and the exact optimal variance coefficient remain separate.


[Actual product Haar outward integration and native local variance conversion](steinerberger-28-sharp-local-geometry/SharpVarianceLocalLeadingFactor.lean): the actual Hausdorff hypothesis implies a moment-defect lower factor 2−2 M_B I−γ for every γ>0, where I is the true ball boundary derivative. Outward physical slice Fubini also formalized. Numerical derivative evaluation and the full optimal coefficient remain open in Lean.


[Actual ambient outward moment lower bound](steinerberger-28-sharp-local-geometry/OutwardAmbientMomentLower.lean): exact ambient Haar-preserving transport and actual radial moment lower in terms of the physical top-profile integral, independently checked. Full scalar calibration and optimal actual variance coefficient remain separate.


**[Sharp actual outward-apex radial moment lower](steinerberger-28-sharp-local-geometry/OutwardActualSharpMomentLower.lean)**: genuine equal-volume compact convex body with actual outward apex and ball sandwich satisfies the calibrated sharp leading radial defect bound with explicit O(h) normalized remainder. Physical Haar polar integration and angular calibration are formalized. Also [matching actual variance conversion](steinerberger-28-sharp-local-geometry/SharpVarianceWitnessLimitNative.lean) yields the two-sided leading factor from any witness family with the stated moment and mismatch rates. The explicit geometric matching witness and full unconditional sharp coefficient remain separate.


**[All-convex uniform local radial-moment candidate coefficient lower](steinerberger-28-sharp-local-geometry/SharpAllConvexMomentLower.lean)**: for every dimension d≥2, all sufficiently Hausdorff-close arbitrary convex equal-volume bodies satisfy the candidate sharp leading radial-moment lower up to any positive loss. Both inward/outward cases and actual Hausdorff geometry proved. The exact geometric matching upper and final sharp variance coefficient remain separate. Actual boundary derivative is also identified with (d+1)/(2d) times the boundary ball potential.


**[Unconditional native local variance sharp-candidate lower](steinerberger-28-sharp-local-geometry/SharpAllConvexVarianceLower.lean)**: for every d≥2 and all sufficiently Hausdorff-close actual centered convex equal-volume competitors, the normalized variance gap is bounded below by the explicit candidate sharp leading coefficient up to arbitrary loss. True ball boundary derivative evaluated exactly and positive conversion factor proved; no extra analytical hypotheses. The matching upper geometric witness remains to be formalized.


[Constructive cone witness geometry](steinerberger-28-sharp-local-geometry/OutwardConeWitnessOuter.lean): actual compact convex cone construction, calibrated quadratic join, exact inner/outer top and bottom. Strict independent Lean verified. Matching upper integral estimates remain in progress.


[Actual cone witness fiber and volume bound](steinerberger-28-sharp-local-geometry/OutwardConeWitnessVolume.lean): exact symmetric-difference fibers, uniform physical slice error and full Haar mismatch bound of order h^((d+1)/2). Strict independently verified. Integrated moment leading limit and normalization remain separate.


**[Complete exact optimal local Hausdorff variance coefficient, all d≥2](steinerberger-28-sharp-local-geometry/SharpVarianceOptimalCoefficient.lean)**: the matching upper witness is now fully formalized, proving the explicit candidate lower constant is actually optimal. For every dimension d≥2, centered convex bodies with unit-ball volume and positive small Hausdorff distance h have the uniform lower kD* h^((d+3)/2) up to arbitrary relative coefficient loss, and an actual normalized compact convex family attains the same coefficient asymptotically at its own Hausdorff distance. k=2[1−(d+1)(2d+1)M_B²/(4d²)] and D*=8(ω_(d−1)/ω_d)U^(d−1)/(d²(d+1)(d+3)), U²=2(d+2)/d. Exact terminal source SHA-256 c91ee5287f6615fcde7f1ebe5dcb34b443a92ff8ee9910bb63073ffe89921fef, strict author and independent Lean verification. This resolves the local sharp coefficient without hidden analytic hypotheses; it is not a finite-H optimizer claim or peer review.


**[Complete arbitrary-volume local sharp coefficient and exact infimum limit](steinerberger-28-sharp-local-geometry/SharpVarianceAllScaleOptimal.lean)**: the same exact coefficient holds at every positive equal-volume radius and every centroid by verified affine transport. The true local variational infimum tends to that coefficient as the dimensionless Hausdorff threshold decreases to zero; no parameter-surjectivity assumption. Exact independently verified Lean SHA69a96cf3931eda5d92390e037dbab267004c5a2a4727da4de67fcc65fc23d932.


[Maximality iff exact coefficient](steinerberger-28-sharp-local-geometry/SharpVarianceMaximalCoefficient.lean): κ is a valid uniform asymptotic local lower coefficient exactly when κ≤C_d, at all positive volumes and centers. Canonical equal-volume radius, strict positivity and axis independence also verified. Fully independent strict Lean checked.


[Full 103-module fresh project-source replay passed](steinerberger-28-sharp-local-geometry/review-r26/cold-replay/README.md): 103/103 successful, 294 printed standard-axiom checkpoints, source hashes unchanged. Separately verified independent new-module replays also pass.


**[Sharp profile rigidity](steinerberger-28-sharp-local-geometry/SharpAsymptoticProfileRigidity.lean)**: every asymptotically optimal admissible convex family has an attaining outward apex and the rescaled upper graph converges in Haar L² to the calibrated cone, for every choice of attaining axes. [Universal radial cost and positive real-power extension](steinerberger-28-sharp-local-geometry/SharpRadialPowerOptimal.lean): the sharp unit-scale local coefficient for continuous radial u with u'(1)>0 is (u'(1)/2)D_d; every positive real power q has (q/2)D_d, with one universal centered witness. All 12 new modules independently strictly replayed from exact source copies. [Scope and verification](steinerberger-28-sharp-local-geometry/review-r27/README.md).


[Uniform sharp profile rigidity](steinerberger-28-sharp-local-geometry/SharpAsymptoticProfileUniform.lean): the local blown-up upper graph convergence is uniform on the whole calibrated closed disk for any actual attaining axes. [Exact radial variational envelope](steinerberger-28-sharp-local-geometry/SharpRadialCostEnvelope.lean): sharp coefficient is the true infimum limit for both all equal-volume convex sets and the centered subclass (and intermediate constraints containing the latter). Strict independent Lean delta verified.


[Full locally uniform blow-up rigidity](steinerberger-28-sharp-local-geometry/SharpAsymptoticFullProfile.lean): actual normalized upper graphs of asymptotically optimal convex families converge uniformly on every fixed bounded transverse disk to a calibrated cone inside U and spherical paraboloid outside U. Also verified [classical real-power ball moment](steinerberger-28-sharp-local-geometry/SharpRealBallRadialMoment.lean). Independent strict Lean delta PASS.


[Full profile endpoint](steinerberger-28-sharp-local-geometry/SharpFullProfileEndpoint.lean): actual attaining axes constructed and local convergence quantified on every fixed disk with explicit matching cone/paraboloid formula. Independently strict Lean verified.


[Actual sharp moment localization](steinerberger-28-sharp-local-geometry/OutwardAmbientLocalPatch.lean): the leading geometric lower bound already lies in the actual radius-4√h ambient patch about an attaining outward axis. Independently strict Lean verified. This is an ingredient, not yet the full apex uniqueness theorem.


[Actual disjoint patch budget](steinerberger-28-sharp-local-geometry/OutwardDisjointPatchBudget.lean) and [second-apex geometry](steinerberger-28-sharp-local-geometry/OutwardSecondApexScalarGap.lean) verified independently: geometric support for asymptotic angular uniqueness, not a claim of the independently verified complete endpoint.


**[Complete asymptotic apex-direction uniqueness](steinerberger-28-sharp-local-geometry/SharpApexDirectionUniqueness.lean)**: any pair of actual attaining outward axes is o(√H) apart, uniformly over all axes for every asymptotically optimal convex family. [Sharp moment localization](steinerberger-28-sharp-local-geometry/SharpApexMomentLocalization.lean) shows the leading defect is exhausted by the actual radius-4√H apex patch. All new exact endpoints independently strictly verified.


[Actual weighted radial defect point-mass concentration](steinerberger-28-sharp-local-geometry/SharpAsymptoticDefectAtom.lean) for moving attaining axes, uniformly bounded Lipschitz tests; also [every continuous test when the axes converge](steinerberger-28-sharp-local-geometry/SharpContinuousDefectAtom.lean). Exact independent strict Lean PASS.


**[Near-attaining apex-direction rigidity](steinerberger-28-sharp-local-geometry/SharpNearApexDirectionUniqueness.lean).** For all dimensions d≥2 and arbitrary asymptotically optimal admissible convex families, any actual point whose normalized outward height differs from the maximum by o(H) has direction within o(√H) of every genuine attaining outward axis. This strengthens exact-apex uniqueness to all near-attaining points. Eight exact source modules independently strictly verified; [scope and replay](steinerberger-28-sharp-local-geometry/review-r30/README.md).

### Local radial-excess profile

[SharpAsymptoticRadialProfile.lean](steinerberger-28-sharp-local-geometry/SharpAsymptoticRadialProfile.lean) gives local uniform convergence of the signed squared-radius excess of the actual upper graph (with the genuine attaining axis) to the calibrated cone/paraboloid profile on every fixed rescaled disk, for arbitrary asymptotically optimal convex families in every d≥2. [CalibratedRadialLevel.lean](steinerberger-28-sharp-local-geometry/CalibratedRadialLevel.lean) determines the exact positive superlevel radius of the limiting scalar profile; this does not yet assert convergence of the actual global angular superlevel sets. Three exact Lean modules independently replayed strictly, [scope and evidence](steinerberger-28-sharp-local-geometry/review-r31-radial/README.md).

**Actual local positive radial level sets.** [SharpActualRadialTopGraph.lean](steinerberger-28-sharp-local-geometry/SharpActualRadialTopGraph.lean) proves authentic top graph points in the closure of each actual body on every fixed scaled disk, and uniform true ambient squared-radius excess convergence. [SharpActualRadialLevelShape.lean](steinerberger-28-sharp-local-geometry/SharpActualRadialLevelShape.lean) proves the local superlevel disk sandwich at any fixed threshold 0<τ<1, using radii a(τ+η) and a(τ−η) for positive η with both thresholds in (0,1). This is a local asymptotic sandwich, not exact finite-height circularity or a global angular superlevel theorem. Both source files independently strict Lean verified; [review](steinerberger-28-sharp-local-geometry/review-r31-actual-radial/README.md).

**Centrally symmetric convex bodies: doubled sharp local lower coefficient.** [SymmetricSharpVarianceLower.lean](steinerberger-28-sharp-local-geometry/SymmetricSharpVarianceLower.lean) proves an unconditional native uniform lower bound with leading candidate 2C_d for centrally symmetric admissible equal-volume centroid-centered convex bodies in all dimensions d≥2, with the same local exponent. The proof adds two antipodal disjoint outward patch budgets, or two excluded inward caps, then transfers the moment lower bound to the true distance variance. Three exact modules independently strict replayed; [scope](steinerberger-28-sharp-local-geometry/review-r31-symmetry-lower/README.md). A matching symmetric witness has a paper proof but its full sharp upper limit is not yet Lean verified; the present modules establish the lower coefficient only.

**Angular radius of high outward points.** [SharpNearRadialLevelAngularBound.lean](steinerberger-28-sharp-local-geometry/SharpNearRadialLevelAngularBound.lean) proves the actual asymptotic upper angular radius bound for thresholds τ≥1/2, using the genuine apex and the previously independently checked local radial profile. [SharpRadialLevelAngularLower.lean](steinerberger-28-sharp-local-geometry/SharpRadialLevelAngularLower.lean) obtains actual points reaching any fixed positive threshold τ<1 with the matching lower angular extent on the inner calibrated disk. For τ∈[1/2,1), these yield the matching limiting maximum angular radius at the paper level. There is no full angular upper theorem below half height or finite-height uniqueness claim. Both exact modules independently strict replayed, [verification](steinerberger-28-sharp-local-geometry/review-r32-angular/README.md).

**Complete symmetric sharp local coefficient, with matching normalized witness.** [SymmetricVarianceOptimalCoefficient.lean](steinerberger-28-sharp-local-geometry/SymmetricVarianceOptimalCoefficient.lean) establishes the uniform sharp lower bound in the centrally symmetric admissible convex class and constructs an actual centrally symmetric equal-volume centered matching family, for every dimension d≥2. The leading local distance-variance coefficient is exactly twice the unrestricted constant L_d at the same exponent (d+3)/2. The proof reflects the actual calibrated cone across the axial zero plane; the symmetric-difference volume and signed weighted moment double exactly, and centroid and volume normalization preserve central symmetry. The actual variance quotient converges to 2L_d. Nine exact source modules independently strictly verified. The conjunction of uniform lower bound and convergent matching witness gives the sharp local coefficient; no separate sInf endpoint or global finite-distance minimizer claim. [Verification](steinerberger-28-sharp-local-geometry/review-r32-symmetric-optimal/README.md).

**Literal sharp local infimum at arbitrary physical scale.** [SymmetricVarianceEnvelope.lean](steinerberger-28-sharp-local-geometry/SymmetricVarianceEnvelope.lean) proves the actual symmetric small-height infimum limit. [SymmetricAllScaleOptimal.lean](steinerberger-28-sharp-local-geometry/SymmetricAllScaleOptimal.lean) transfers it to any fixed center and positive radius with dimensionless Hausdorff deficiency: the actual infimum of the variance deficit quotient over 0<h≤ρ converges to 2L_d as ρ decreases to zero, with a uniform lower estimate and genuine symmetric matching family. This is the full sharp local coefficient theorem for the centrally symmetric convex class, not a global finite-height minimizer. Four new exact modules independently strict verified; [replay](steinerberger-28-sharp-local-geometry/review-r32-symmetry-all-scale/README.md).

**Canonical sharp symmetric coefficient and antipodal defect localization.** [SymmetricCanonicalOptimal.lean](steinerberger-28-sharp-local-geometry/SymmetricCanonicalOptimal.lean) characterizes the valid local lower coefficients by κ≤2L_d, including canonical centroid/equal-volume ball normalization. [SymmetricApexLocalization.lean](steinerberger-28-sharp-local-geometry/SymmetricApexLocalization.lean) establishes for genuine asymptotically sharp symmetric families actual attaining outward antipodal axes (eventually), with each radius-4√h patch carrying the entire corresponding leading weighted radial-defect mass D_d, and the remaining weighted defect tending to zero at the leading scale. This gives a native two-patch concentration statement without requiring a supplied asymptotic moment or chosen apex in the existence endpoint. No full two-tip profile or finite-height unique shape asserted. Six sources independently strictly verified; [replay](steinerberger-28-sharp-local-geometry/review-r32-symmetry-localization/README.md).


**Moving antipodal defect atoms and near-apex projective control.** [SymmetricDefectAtoms.lean](steinerberger-28-sharp-local-geometry/SymmetricDefectAtoms.lean) proves convergence of the normalized true weighted radial defect against uniformly bounded uniformly Lipschitz varying tests to two moving antipodal atoms of mass D_d each, at genuine attaining axes. [SymmetricNearApexDirections.lean](steinerberger-28-sharp-local-geometry/SymmetricNearApexDirections.lean) gives an eventual 8√h upper bound on projective chord distance from any genuine at-least-half-height radial point to an attaining axis pair. This is an O(√h) bound, not a claim of little-o or finite-height uniqueness. Three new exact sources independently strictly verified. [Verification](steinerberger-28-sharp-local-geometry/review-r33-symmetric-atoms/README.md).


**Actual symmetric two-tip profile rigidity.** [SymmetricAsymptoticFullUniform.lean](steinerberger-28-sharp-local-geometry/SymmetricAsymptoticFullUniform.lean) proves locally uniform convergence of the true top graph at either chosen attaining axis to the calibrated cone/paraboloid profile on every fixed transverse disk, using half of the actual centrally symmetric radial moment. [SymmetricActualRadialLevelShape.lean](steinerberger-28-sharp-local-geometry/SymmetricActualRadialLevelShape.lean) yields the true top-graph superlevel sandwich and [SymmetricAngularLower.lean](steinerberger-28-sharp-local-geometry/SymmetricAngularLower.lean) its projective angular lower bound. [SymmetricNearApexUniqueness.lean](steinerberger-28-sharp-local-geometry/SymmetricNearApexUniqueness.lean) proves that actual near-attaining directions with relative radial debt tending to zero have projective distance o(√h) from the chosen true antipodal pair. [SymmetricContinuousDefectAtoms.lean](steinerberger-28-sharp-local-geometry/SymmetricContinuousDefectAtoms.lean) gives the actual weighted defect atom limit for every continuous test when selected attaining axes converge. These are asymptotic rigidity theorems in the centrally symmetric class, not a finite-height classification or arbitrary-shape uniqueness. Twelve new exact modules independently strict verified; [verification](steinerberger-28-sharp-local-geometry/review-r33-symmetric-profile/README.md).


**Uniform projective uniqueness and actual all-positive-level angular limits.** [SymmetricUniformProjectiveUniqueness.lean](steinerberger-28-sharp-local-geometry/SymmetricUniformProjectiveUniqueness.lean) makes near-attaining axis uniqueness uniform and gives the actual attaining projective diameter o(√h). [PositiveRadialLevelAxisBound.lean](steinerberger-28-sharp-local-geometry/PositiveRadialLevelAxisBound.lean) localizes every fixed positive level using genuine radial points. [PositiveAngularUpper.lean](steinerberger-28-sharp-local-geometry/PositiveAngularUpper.lean) and [SymmetricAngularUpper.lean](steinerberger-28-sharp-local-geometry/SymmetricAngularUpper.lean) give the matching upper angular estimates for every fixed 0<τ<1, supplementing the previously established lower bounds for unrestricted one-tip and symmetric antipodal near-optimal families. These are max chordal radii at the √h scale, not an exact finite-h shape or full projected-set Hausdorff statement. Seven further exact modules independently strict replayed; the complete 19-source delta has a 170-source closure and 26 standard checkpoints. [Verification](steinerberger-28-sharp-local-geometry/review-r33-positive-level/README.md).


**True projected superlevel set rigidity.** [SymmetricProjectedDisk.lean](steinerberger-28-sharp-local-geometry/SymmetricProjectedDisk.lean) now gives Hausdorff convergence of the entire actual oriented-hemisphere transverse projection of genuine positive radial directions, scaled by h^(-1/2), to the calibrated closed disk, for every fixed 0<τ<1 in the centrally symmetric asymptotically optimal class. This is a full set convergence statement, not only its maximal radius; no simultaneous τ→0 or finite-h exact classification. Two new independent strict modules, [verification](steinerberger-28-sharp-local-geometry/review-r33-projected-disk/README.md).

[ProjectedDisk.lean](steinerberger-28-sharp-local-geometry/ProjectedDisk.lean) proves the matching full actual transverse projected-set Hausdorff convergence in the unrestricted asymptotically sharp class with a single attaining tip. Both classes now have calibrated disk convergence for every fixed 0<τ<1. The final independent geometry delta consists of 23 new exact modules, 174 recursive source files and 30 standard-axiom checkpoints. [Verification](steinerberger-28-sharp-local-geometry/review-r33-projected-disk/README.md).


**Genuine inward radial-deficiency localization and calibrated annular rigidity (R41).** For actual asymptotically optimal convex families with positive Hausdorff height h→0 and a genuine attaining outward axis, [NegativeRadialLevelAxisBound.lean](steinerberger-28-sharp-local-geometry/NegativeRadialLevelAxisBound.lean) and [SymmetricNegativeRadialLevelAxisBound.lean](steinerberger-28-sharp-local-geometry/SymmetricNegativeRadialLevelAxisBound.lean) prove that every direction f with a strictly missing radial point (1−τh)f, for fixed 0<τ≤1, lies within 10√h of the attaining axis or the attaining antipodal axes in the centrally symmetric class. [CalibratedNegativeDimension.lean](steinerberger-28-sharp-local-geometry/CalibratedNegativeDimension.lean) identifies the exact negative minimum of the limiting signed radial-excess profile as −1/[d(d+2)]. [SharpActualNegativeAnnulusHausdorff.lean](steinerberger-28-sharp-local-geometry/SharpActualNegativeAnnulusHausdorff.lean) and its [symmetric counterpart](steinerberger-28-sharp-local-geometry/SymmetricActualNegativeAnnulusHausdorff.lean) identify the actual negative top-graph level sets on every fixed transverse disk of radius at least the calibrated radius. [NegativeProjectedAnnulusActual.lean](steinerberger-28-sharp-local-geometry/NegativeProjectedAnnulusActual.lean) goes further: for each fixed 0<τ<1/[d(d+2)], the *entire true oriented-hemisphere projection of missing-ray directions*, scaled by h^(−1/2), converges in Hausdorff distance to the calibrated annulus with radii c±√(c²−2(1+τ)), where c=(1+T²/2)/T and T=√(2(d+2)/d). This holds for both unrestricted and centrally symmetric sharp classes in every d≥2. It is an asymptotic set-limit result, not a finite-height exact circularity, endpoint or global optimizer classification. All 22 exact new modules have independent strict source-first Lean replays, with 43 printed standard-axiom checkpoints. [Localization audit](steinerberger-28-sharp-local-geometry/review-r41-localization/AUDIT.md) · [Negative profile audit](steinerberger-28-sharp-local-geometry/review-r41-negative-profile/AUDIT.md) · [Actual projected annulus audit](steinerberger-28-sharp-local-geometry/review-r41-projected-annulus/AUDIT.md).


**Exact deepest inward defect and actual centered inradius (R41).** [SharpActualNegativeExtrema.lean](steinerberger-28-sharp-local-geometry/SharpActualNegativeExtrema.lean) and [SymmetricActualNegativeExtrema.lean](steinerberger-28-sharp-local-geometry/SymmetricActualNegativeExtrema.lean) show that on every fixed rescaled transverse disk containing the calibrated radius, the infimum of the genuine signed squared-radius excess tends to −D_d, with D_d=1/[d(d+2)]; any near-minimal sequence has transverse radius tending to c. The [unrestricted](steinerberger-28-sharp-local-geometry/SharpActualNegativeVertexSphere.lean) and [symmetric](steinerberger-28-sharp-local-geometry/SymmetricActualNegativeVertexSphere.lean) relaxed near-minimum sets contain the full model vertex sphere for the stated positive tolerances η and have Hausdorff distance at most 2√η; the literal zero-tolerance set is not asserted to be nonempty. [GlobalInwardDepthLimit.lean](steinerberger-28-sharp-local-geometry/GlobalInwardDepthLimit.lean) establishes the actual global supremal missing-ray fraction tends to D_d in both sharp classes. [CenteredInradiusDepthLimit.lean](steinerberger-28-sharp-local-geometry/CenteredInradiusDepthLimit.lean) proves that the true centered inradius r_c of the normalized convex body, defined by the supremum of all nonnegative radii of actual contained closed balls, satisfies (1−r_c)/h → D_d. This is a first-order asymptotic formula with the same inward coefficient in both classes despite their different sharp variance coefficients. No claim about an optimally moved center or finite-height equality. Twelve exact new modules were independently source-first replayed, with 31 standard-axiom checkpoints. [Extrema audit](steinerberger-28-sharp-local-geometry/review-r41-extrema/AUDIT.md) · [Global depth audit](steinerberger-28-sharp-local-geometry/review-r41-global-depth/AUDIT.md) · [Centered inradius audit](steinerberger-28-sharp-local-geometry/review-r41-centered-inradius/AUDIT.md).


**Near-deepest true missing rays and exact rescaled annular inclusions (R41).** [NearDeepestRayActual.lean](steinerberger-28-sharp-local-geometry/NearDeepestRayActual.lean) and [NearDeepestRaySymmetricUnoriented.lean](steinerberger-28-sharp-local-geometry/NearDeepestRaySymmetricUnoriented.lean) show that any eventual actual missing-ray sequence with variable relative threshold τ_i→D_d has rescaled transverse radius tending to the calibrated vertex c, with no preselected orientation in either sharp class. They do not assume finite-height deepest-ray attainment. [NegativeProjectedExactSandwichActual.lean](steinerberger-28-sharp-local-geometry/NegativeProjectedExactSandwichActual.lean) strengthens projected Hausdorff convergence to genuine two-sided set inclusions: for fixed η>0 and 0<τ−η<τ+η<D_d, the actual projected missing-ray set lies eventually between the annuli at levels τ+η and τ−η whose both radii are divided by s=1−τh. The inner inclusion uses an exact unit-ray parameterization, not merely an approximation of nearby directions. This gives an exact positive-margin sandwich in both sharp classes. It is not equality at η=0, a finite-height classification, or a claim of projected volume convergence. All six additional exact source modules independently strict replayed, nine standard-axiom checkpoints. [Near-deepest review](steinerberger-28-sharp-local-geometry/review-r41-near-deepest/AUDIT.md) · [Exact inclusion review](steinerberger-28-sharp-local-geometry/review-r41-exact-sandwich/README.md).


**Measurable actual negative angular projection, exact Haar-volume limit, and symmetric-difference convergence (R42).** [ProjectedNegativeMeasurable.lean](steinerberger-28-sharp-local-geometry/ProjectedNegativeMeasurable.lean) proves that the genuine projected missing-ray set is exactly the intersection of the closed scaled transverse disk and a continuous preimage of the closed body's complement, hence Borel. [ProjectedHemisphereHomeomorph.lean](steinerberger-28-sharp-local-geometry/ProjectedHemisphereHomeomorph.lean) and [ProjectedNegativeActualOpen.lean](steinerberger-28-sharp-local-geometry/ProjectedNegativeActualOpen.lean) give the exact hemisphere chart and eventual ambient openness for fixed positive level in the two sharp classes. [ActualNegativeProjectedHaarVolume.lean](steinerberger-28-sharp-local-geometry/ActualNegativeProjectedHaarVolume.lean) proves that its actual moving transverse Haar volume, divided by the actual unit-ball Haar volume, tends to b(τ)^(d−1)−a(τ)^(d−1), where a,b are the calibrated inner and outer radii, for every fixed 0<τ<D_d. [NegativeProjectedSymmDiffActual.lean](steinerberger-28-sharp-local-geometry/NegativeProjectedSymmDiffActual.lean) proves the normalized Haar measure of the full symmetric difference from the unscaled calibrated annulus tends to zero. This controls both missing and excess volume, rather than relying on Hausdorff convergence alone. Both results cover the unrestricted and centrally symmetric asymptotically sharp families with a genuine attaining outward axis. No spherical surface measure, finite-height exact equality, variable threshold, or free-center optimizer claim is made here. All 11 new exact modules independently strict source-replayed (26 printed standard-axiom checkpoints). [Measurability](steinerberger-28-sharp-local-geometry/review-r42-measurable/AUDIT.md) · [Openness](steinerberger-28-sharp-local-geometry/review-r42-open/AUDIT.md) · [Volume and symmetric-difference audit](steinerberger-28-sharp-local-geometry/review-r42-volume-symmdiff/AUDIT.md).


**Actual uniformly bounded Borel test integrals (R42).** [ActualNegativeProjectedTests.lean](steinerberger-28-sharp-local-geometry/ActualNegativeProjectedTests.lean) applies the exact measurable-set integral bound \(|\int_S f-\int_A f|≤M\mu(S\triangle A)\) to the genuine projected negative level and the calibrated annulus, normalized by the actual transverse Haar unit-ball measure. For both sharp classes, the difference tends to zero for every family of uniformly bounded measurable real tests on the corresponding moving transverse spaces. This compares integrals on the same space at each index; it does not assert weak convergence in an arbitrarily identified common space or conditional-probability normalization. Three exact new modules independently strict replayed, six standard-axiom checkpoints. [Verification](steinerberger-28-sharp-local-geometry/review-r42-bounded-tests/AUDIT.md).


**Actual radial moments, conditional distribution, and full solid angle (R42).** [ActualNegativeProjectedHaarPowerMoment.lean](steinerberger-28-sharp-local-geometry/ActualNegativeProjectedHaarPowerMoment.lean) establishes, for every fixed natural k, normalized actual radial power integrals tending to m/(m+k)·(b^(m+k)−a^(m+k)), m=d−1. [NegativeProjectedRadialCDF.lean](steinerberger-28-sharp-local-geometry/NegativeProjectedRadialCDF.lean) establishes the conditional radial distribution for fixed r≥0, with limit max(0,min(b,r)^m−a^m)/(b^m−a^m). [SolidAngleVolumeLimitActual.lean](steinerberger-28-sharp-local-geometry/SolidAngleVolumeLimitActual.lean) proves the oriented true unit-ball ray-cone Haar volume divided by (√h)^m times the transverse unit-ball volume tends to (b^m−a^m)/d. [SolidAngleProbabilityFraction.lean](steinerberger-28-sharp-local-geometry/SolidAngleProbabilityFraction.lean) proves the actual whole missing-ray unit-ball mass fraction, divided by (√h)^m, tends to ω_m/(dω_d)·(b^m−a^m), exactly doubled for centrally symmetric asymptotically sharp bodies. These are fixed-level results, with 0<τ<D_d; no assertion of equivalence to Hausdorff sphere area. Twenty new exact modules independently strict replayed (51 printed standard-axiom checkpoints).


**Canonical spherical probability and positive level disks (R42).** [CanonicalSphereLimitActual.lean](steinerberger-28-sharp-local-geometry/CanonicalSphereLimitActual.lean) establishes the same sharp whole missing-direction fraction limit for the normalized canonical Haar-induced sphere measure `Measure.toSphere`, with exact equality to the ambient unit-ball sector probability, including the symmetric factor two. This is the canonical measure, not a separate Hausdorff-area theorem. [PositiveProjectedHaarActual.lean](steinerberger-28-sharp-local-geometry/PositiveProjectedHaarActual.lean) proves that, for fixed 0<τ<1 and margins 0<τ−η<τ+η<1, the genuine oriented projected positive ray level is eventually sandwiched between closed disks of radii a(τ+η)/(1+τh) and a(τ−η)/(1+τh); normalized Haar measure tends to a(τ)^m, and the normalized absolute symmetric difference with the unscaled disk tends to zero. This covers both asymptotically sharp classes. The squeeze does not require measurability of the projected set; positive-level Borel measurability is not asserted by these modules. Seven new exact modules independently strict source-replayed (16 printed standard-axiom checkpoints).


**Positive-level Borel measurability (R42 final).** [PositiveProjectedMeasurable.lean](steinerberger-28-sharp-local-geometry/PositiveProjectedMeasurable.lean) independently proves the genuine positive projected set is the intersection of a closed scaled transverse disk and a continuous chart preimage of the body. If the body is closed and convex, contains zero, and the test radius and scale are positive, the projected set is closed and Borel; the actual unit-admissible closures satisfy the hypotheses when 0<h<1 and τ≥0. Together with the previous exact positive disk squeeze this gives true measurable positive-level Haar volume and symmetric-difference limits. One new exact module independently strict replayed, four standard-axiom checkpoints.


**Uniform quantitative rigidity of the actual local profile (R43).** [QuantitativeProfileResidual.lean](steinerberger-28-sharp-local-geometry/QuantitativeProfileResidual.lean) proves a finite-scale pointwise coercivity estimate on the entire calibrated transverse disk: the actual normalized residual dominates c_d·min(|profile discrepancy|,1)^(d+1), with an explicit positive dimension-dependent c_d. [QuantitativeVarianceProfile.lean](steinerberger-28-sharp-local-geometry/QuantitativeVarianceProfile.lean) transfers it to the actual unrestricted variance ratio, uniformly in the admissible body and attaining outward axis, at every sufficiently small h for each fixed conversion tolerance γ. The displayed budget is the ratio deficit plus γ times the sharp moment coefficient and the explicit O(h) error. It implies the uniform pointwise tolerance whenever the budget is below the explicit (d+1)-power threshold. The small-h cutoff still depends existentially on γ; this is not a fully explicit modulus in h and δ alone or a claim of sharpness of the coercivity coefficient. [UniformVarianceMomentConversion.lean](steinerberger-28-sharp-local-geometry/UniformVarianceMomentConversion.lean) verifies the general conversion without assuming an attaining outward direction. Three exact modules independently strict source-replayed, six standard-axiom checkpoints; 130-source exact closure.


**[Weak-moment bridges for global optimizer stability](steinerberger-28-global-stability-moments/) (R43).** For weakly convergent probability laws with a common second-moment bound (and finite second moment of the limit), actual pair means converge and centering is preserved. A separate scalar identity transfers variance and mean convergence to second moments under the exact centered variance identity. Both modules independently strict replayed. These are ingredients, not yet the full global minimizing-sequence stability or Wasserstein-2 theorem for fixed-volume regions.


**Completely explicit actual variance conversion neighborhood (R44).** [ExplicitVarianceConversionCutoff.lean](steinerberger-28-sharp-local-geometry/ExplicitVarianceConversionCutoff.lean) removes the previously existential small-Hausdorff-neighborhood cutoff in the leading moment comparison, for every d≥2, closed bounded convex K, equal unit-ball volume and centroid zero. For an ambient unit vector e and fixed requested γ>0, let M be the true pair mean of the unit-ball probability β, I its actual boundary radial derivative, ε=min(1,γ/[8(M+1)]), δ_lin=min(ε·min(1,ε/8)/2,ε), and δ_var=min(δ_lin,1,γ/[12(I+2)^2])>0. If h(K,B)<δ_var then (k−γ)G≤V(K)−V(B), with the exact previously identified leading factor k and actual nonnegative radial second-moment surplus G. [ExplicitBallPotentialRemainder.lean](steinerberger-28-sharp-local-geometry/ExplicitBallPotentialRemainder.lean) proves the actual integrated norm-kernel error bound 2|s|q+s²/(2q) for 0<q≤1, which yields the explicit squared-radius linearization and radial exchange estimates. These bounds are explicit, not asserted optimal. All five new exact modules independently strict source-replayed, twelve standard-axiom checkpoints, 29-source exact closure.


**Finite-scale actual quantitative profile with explicit cutoff (R44).** [ExplicitQuantitativeVarianceProfile.lean](steinerberger-28-sharp-local-geometry/ExplicitQuantitativeVarianceProfile.lean) replaces the existential small-h restriction in the R43 unrestricted profile coercivity and uniform pointwise tolerance by the explicit conditions h≤1/64 and h<δ_var(e₀,γ) from the actual unit-ball constants, for 0<γ<k. On the calibrated transverse disk at a genuine attaining outward axis, (k−γ)c_d·min(|profile discrepancy|,1)^(d+1) is bounded by the actual variance-ratio deficit plus γD+(k−γ)hB (the explicit sharp moment coefficient D and moment error B of the preceding modules). Consequently any prescribed 0<ε≤1 satisfying the displayed budget threshold controls every point of that disk. [ExplicitUnitVarianceMomentConversion.lean](steinerberger-28-sharp-local-geometry/ExplicitUnitVarianceMomentConversion.lean) gives the finite-scale actual convergence-factor and moment-residual inequalities. Two new exact modules independently strict source-replayed (four standard-axiom checkpoints, 137-source exact closure). This is not a claim of optimal pointwise rate or symmetric-family result yet.


**Direct finite-height quantitative rigidity without a free conversion parameter (R44).** [VarianceCutoffQuadratic.lean](steinerberger-28-sharp-local-geometry/VarianceCutoffQuadratic.lean) proves the actual dimension-independent bound δ_var(e,γ)≥γ²/9216 for unit e and 0<γ≤1. [VarianceSqrtHeightScale.lean](steinerberger-28-sharp-local-geometry/VarianceSqrtHeightScale.lean) certifies γ=100√h for every 0<h≤h₀, where h₀=(min(1,k/2))²/10000>0. [ExplicitProfileSqrtHeightRate.lean](steinerberger-28-sharp-local-geometry/ExplicitProfileSqrtHeightRate.lean) therefore proves the actual unrestricted finite-scale profile inequality (k/2)c_d·min(|profile discrepancy|,1)^(d+1) ≤ Vratio−sharp coefficient+(100D+kB)√h, on the full calibrated transverse disk at a genuine attaining outward axis, with explicit positive c_d and moment constants D,B. The associated actual uniform pointwise ε-budget statement needs no independently chosen γ or existential h-cutoff. For an asymptotically sharp family this is a quantitative modulus in the normalized deficit and height; no claim of optimal rate or coefficient, and it concerns the specified normalized local geometry, not global arbitrary measurable-set stability. Three new exact modules independently strict source-replayed, eight standard-axiom checkpoints; final 140-source closure.


**Weighted symmetric difference and actual transport couplings (R44).** [WeightedSymmDiff.lean](steinerberger-28-global-stability-moments/WeightedSymmDiff.lean) proves weighted symmetric-difference convergence from ordinary symmetric-difference mass convergence and convergence of weighted integrals, for a nonnegative weight bounded on the finite-measure target. [WeightedQuantitative.lean](steinerberger-28-global-stability-moments/WeightedQuantitative.lean) proves an explicit bound by the absolute moment error plus twice the bound on the weight times the reference missing mass. [OverlapCoupling.lean](steinerberger-28-global-stability-moments/OverlapCoupling.lean) constructs the actual diagonal-common-part plus normalized residual-product probability coupling for two uniform restrictions of equal mass, with exact marginals and squared transport cost ≤2 times the quadratic weighted symmetric difference. [CouplingInf.lean](steinerberger-28-global-stability-moments/CouplingInf.lean) verifies the corresponding infimum of actual squared coupling costs and convergence to zero under the given moment and mass hypotheses. This is a genuine generic coupling bridge, not yet the actual whole minimizing-sequence shell convergence theorem. Four exact modules independently strict source-replayed; eight standard-axiom checkpoints.


**Direct explicit rate in the centrally symmetric class (R44).** [SymmetricFiniteMomentResidual.lean](steinerberger-28-sharp-local-geometry/SymmetricFiniteMomentResidual.lean) and [ExplicitQuantitativeSymmetricVarianceProfile.lean](steinerberger-28-sharp-local-geometry/ExplicitQuantitativeSymmetricVarianceProfile.lean) extend the actual half-moment budget and doubled sharp coefficient to the same explicit conversion neighborhood. [ExplicitSymmetricProfileSqrtHeightRate.lean](steinerberger-28-sharp-local-geometry/ExplicitSymmetricProfileSqrtHeightRate.lean) proves for genuine symmetric admissible K with any chosen attaining outward tip and 0<h≤the explicit h₀: k·c_d·min(|profile discrepancy|,1)^(d+1) ≤ Vratio−2·sharp coefficient+2(100D+kB_s)√h, with the corresponding exact uniform untruncated ε-budget test. Result is finite-scale on the full calibrated disk; neither the O(√h) correction nor the coercivity exponent/constant is asserted optimal. Three new exact modules independently strict source-replayed (five standard-axiom checkpoints; final 160-source closure).


**Exact real-root form of the quantitative modulus (R44).** [ExplicitProfileRootModulus.lean](steinerberger-28-sharp-local-geometry/ExplicitProfileRootModulus.lean) and [ExplicitSymmetricProfileRootModulus.lean](steinerberger-28-sharp-local-geometry/ExplicitSymmetricProfileRootModulus.lean) give the literal pointwise real-power bound on the actual entire calibrated disk in each sharp class: writing A=(k/2)c_d (unrestricted) or k c_d (symmetric) and B for the appropriate explicit nonnegative variance-deficit-plus-height budget above, min(|profile discrepancy|,1)≤(B/A)^(1/(d+1)). When B<A the actual untruncated absolute discrepancy satisfies that same bound. This is a fully explicit local quantitative modulus, with no assertion of an optimal exponent or coefficient. Two new exact modules independently strict source-replayed (three standard-axiom checkpoints; final 162-source closure).


**Global mass stability of the actual unrestricted minimizing shell (R45).** [GlobalShellMassActual.lean](steinerberger-28-global-mass-stability/GlobalShellMassActual.lean) proves for every d≥5 and prescribed positive finite volume that the finite extended variance minimum M is attained, all equal-volume competitors satisfy V≥M, and for every ε>0 there is δ>0 such that every measurable region A with V(A)<M+δ is within normalized symmetric-difference mass ε of an exact minimizing positive-hole spherical shell of the same volume, up to its center. No convexity or boundedness is required of A; infinite-second-moment competitors are included in the extended objective. This is a global qualitative stability result, not an explicit modulus or a standalone uniqueness/W₂ theorem. Two fresh modules plus exact original compactness/convex-gap baseline independently rebuilt from source (89 standard-axiom endpoints total). [Reproduction](steinerberger-28-global-mass-stability/).

**Free-center inball foundations (R45).** [BodySupportCore.lean](steinerberger-28-sharp-local-geometry/BodySupportCore.lean) and [FreeInball.lean](steinerberger-28-sharp-local-geometry/FreeInball.lean) formalize actual compact support, Lipschitz signed slack, the exact closed-ball containment criterion at any proposed center, and attainment of the free inradius over all centers. For an origin-symmetric convex set the free-radius supremum equals the centered-radius supremum exactly. This is the generic foundation, not yet an unrestricted free-inradius asymptotic or optimal center shift. Two new exact modules independently strict replayed, eight standard-axiom checkpoints.


**Quadratic-weighted minimizing subsequence stability (R45).** [GlobalShellWeightedSubsequence.lean](steinerberger-28-global-mass-stability/GlobalShellWeightedSubsequence.lean) proves that every actual centered fixed-cap minimizing sequence of measurable uniform regions with finite second moments admits a strictly increasing subsequence converging in both normalized ordinary symmetric-difference mass and normalized quadratic weighted symmetric-difference mass to a centered exact minimizing positive-hole shell. The proof uses the actual weak moment continuity and mass saturation, then the exact centered variance identity to obtain second moment convergence. No explicit uniform rate or separate whole-sequence convergence/transport claim in this endpoint. Exact fresh source independently strict replayed, one standard-axiom endpoint, with the independently replayed weak-moment bridges as prior dependencies.


**Linear conversion cutoff from an actual quadratic potential remainder (R45).** [UnitBallInverseDistance.lean](steinerberger-28-sharp-local-geometry/UnitBallInverseDistance.lean) establishes integrability and the bound ≤5 for the actual inverse distance integrated against uniform unit-ball probability in d≥2; the omitted singular point is null. [UnitBallQuadraticPotential.lean](steinerberger-28-sharp-local-geometry/UnitBallQuadraticPotential.lean) consequently gives the actual potential Taylor remainder ≤(5/2)s² for all real radial s at a unit e. [LinearVarianceConversionCutoff.lean](steinerberger-28-sharp-local-geometry/LinearVarianceConversionCutoff.lean) and [VarianceCutoffLinear.lean](steinerberger-28-sharp-local-geometry/VarianceCutoffLinear.lean) improve the explicit leading-factor variance-to-moment cutoff from the earlier quadratic lower bound to δ_var,lin≥γ/108 for 0<γ≤1. [LinearProfileCoercivity.lean](steinerberger-28-sharp-local-geometry/LinearProfileCoercivity.lean) applies that cutoff to the actual finite-scale general and symmetric profile coercivity and pointwise tolerance. This is the explicit fixed-γ linear-cutoff theorem; the separate no-free-γ direct O(h) height-budget endpoint is not asserted by this release. Eight new exact modules independently strict source-replayed, fifteen standard-axiom checkpoints. No optimality claim for constants.


**Improved direct linear-height profile budget in both actual sharp classes (R45).** [LinearProfileDirect.lean](steinerberger-28-sharp-local-geometry/LinearProfileDirect.lean) chooses γ=128h at the explicit h₀=min(1,k/2)/128. For 0<h≤h₀ and a genuine attaining tip, it proves (k/2)c_d·min(|dev|,1)^(d+1)≤Vratio−sharp coefficient+(128D+kB)h in the unrestricted class, and k c_d·min(|dev|,1)^(d+1)≤Vratio−2 sharp coefficient+2(128D+kB_s)h in the centrally symmetric class, on the actual full calibrated disk. It also gives exact uniform ε-tolerance tests and real-root bounds, with untruncated absolute deviation when the corresponding budget B_total is smaller than its positive leading coefficient. Thus the additive error in the profile-deficit budget is O(h), improving the previous O(√h) correction; it does not assert that the deviation itself is O(h) or that the rate is optimal. Final exact source independently strict replayed with nine standard-axiom endpoints, 168-source closure. The entire R45 nine-module linear chain has twenty-four printed standard-axiom endpoints.


### R45: sharp near-extremizer free inball geometry (independent strict Lean)
For actual calibrated near-extremizing convex bodies, support excess away from the selected tip (or antipodal tips) is uniformly subleading, and all minimal support normals lie in shrinking tip patches. The centered support deficit divided by Hausdorff height converges to D = 1/[d(d+2)]. For centrally symmetric bodies the free largest inscribed ball is centered and has the same deficit. For unrestricted bodies the actual free radius deficit divided by height converges to D/2. The generic center transfer and limit are also verified, but the actual unrestricted free-center conclusion is verified in the follow-up below. Off-tip direction perturbations are verified separately. Sources and strict independent replay logs: `review-r45-free-inball/`.

The global moment package also includes exact generic coupling translation invariance and the weighted transport bound; no actual uniform global transport theorem is claimed.

R45 follow-up independently verifies the actual unrestricted free-center limit: every maximal inball center x satisfies x/h + (D/2)e → 0, without claiming finite-height uniqueness. It also verifies the actual uniform bounded-center support-slack profile max(||z||, D + ⟨e,z⟩) for z in every fixed bounded ball (unrestricted). The symmetric two-tip uniform profile is included in the R46 follow-up below.


### R46 symmetric uniform slack profile
For actual origin-symmetric asymptotically optimal unit convex bodies, with the chosen exact outward apex e, the scaled centered-shift slack deficit tends uniformly over every fixed bounded ball of centers z to max(||z||, D + |⟨e,z⟩|), where D = 1/[d(d+2)]. Both the generic and actual symmetric modules passed independent strict Lean replay (the reused OffTipDirection prerequisite had already been published). No uniformity over unbounded z or finite-height uniqueness is claimed.


### R47: actual feasible inball center sets
At each fixed scaled radius deficit t > D/2 (unrestricted) or t > D (origin-symmetric), with D = 1/[d(d+2)], the scaled centers of the actual contained balls of radius 1−th are eventually nonempty and converge in Hausdorff distance to the moving-axis model sets. The unrestricted set is the ball ||z||≤t intersected with ⟨e,z⟩≤t−D; the symmetric set instead satisfies |⟨e,z⟩|≤t−D. This uses actual sharp near-extremizer families and their exact selected apex e. The strict threshold is essential; no finite-height existence at critical t or uniqueness of centers is claimed. Five exact source modules, thirteen standard-axiom checkpoints, independently strict replay; see `review-r47-center-sets/`.


### R47: optimal translations of a fixed-radius ball
For actual sharp near-extremizing unit convex bodies with selected outward apex e and centered Hausdorff height h→0, the uniform bounded-center outer support profile is max(||z||,1−⟨e,z⟩) (unrestricted) and max(||z||,1+|⟨e,z⟩|) (origin-symmetric). Combining with the corresponding actual inner profiles and exact Hausdorff support identity yields the unrestricted best translated **unit-radius** ball limit: the infimum of Hausdorff distance over all translation centers divided by h tends to (1+D)/2, with D=1/[d(d+2)]. The explicit axial shift h(1−D)e/2 attains the leading limit. The centered origin-symmetric fixed-unit-radius optimum is exactly h. No unique center, arbitrary radius, or finite-distance global variance optimizer is asserted. Seven exact fresh modules independently strictly replayed against the byte-checked pinned prior closure (17 standard-axiom endpoints); this is a delta replay, not a fresh independent rebuild of all 200 underlying source files. See `review-r47-fixed-ball-minimax/`.

### R48: arbitrary-radius uniform Hausdorff profile
Three exact Lean modules independently replayed: support extrema for arbitrary nonnegative ball radius, actual asymptotically optimal one-tip and symmetric two-tip Hausdorff profiles uniformly over every allowed radius perturbation and bounded center shift, and the generic scalar minimax core. The actual final unrestricted-radius minimax wrapper has not completed independent replay and is not included. See the source manifest and verification log.

### R48: exact generic quadratic stability bridges
These three independently source-replayed Lean modules verify the generic quadratic increment from explicit limiting margins, the conditional mean-envelope algebra and pure-gap transfer, the exact unit-window symmetric-difference parameter relation, a local differentiability secant bound and subsequence-to-locality transfer. They are ingredients for the actual pure variance quantitative shell stability theorem; that full actual theorem, all-dimensional uniqueness, and the quadratic Wasserstein inequality are not established by these generic modules.

## All-dimensional classification: common optimizer interface (R49)

The original fixed-volume minimizing-shape classification was already proved in the separate dimension-specific formal packages in the table above. [R49's audited inventory and common Lean interfaces](steinerberger-28-all-dimension-assembly/) add nine exact independently source-replayed modules: isometric transport preserving extended variance, conditional model dispatch, ball and shell optimizer iff bridges, and a single common conditional actual canonical-shape/value statement. These are genuine general Lean theorems, not an unconditional compilation of all case-specific donor modules in a single environment. The alternative full-interval finite-dimensional critical-point paper certificate is a separate proof path; its generic sign transfer is formalized, but its full actual analytic/arithmetic hypotheses are not claimed here. AI assistance is disclosed; no peer-review or priority claim.

[Low odd scalar certificates](steinerberger-28-low-odd-scalar/): exact independently replayed unique roots and rational brackets for dimensions 5, 7, 9 and 11, using the common scalar library. They simplify the later generic ambient-geometry assembly; they are not a new Borel optimizer or derivative theorem.

[Canonical positive dilation](steinerberger-28-all-dimension-assembly/CanonicalDilation.lean) independently verifies the actual extended variance factor s², Haar volume factor s^d, exact uniform-law dilation and fixed-value transport. It includes infinite variance and is an exact general scaling theorem, not a replacement for the actual assembled dimensional minimizer theorem.

[Actual dimension-one ambient transfer](steinerberger-28-all-dimension-assembly/CanonicalLineAnySpace.lean): the unchanged strict interval source and two new wrappers were independently rebuilt. The completed canonicalBallAt theorem now applies to every real finite-dimensional inner-product space of dimension one and positive finite volume, with no native-case theorem premise. Higher dimension actual branch assembly remains separate.


### R50: positive sharp values, completed Lebesgue sets and exact scaling

[Five further independently source-replayed modules](steinerberger-28-all-dimension-assembly/#r50-completed-lebesgue-sets-and-sharp-physical-volume-constants) complete the actual unconditional rank-one master theorem, strict positivity of extended uniform-law variance, completion-measurable representative and optimizer-equality transfer, and exact attained fixed-volume scaling for the literal variance infimum. The latter classification/infimum conclusions use the stated Borel or unit-volume canonical-shape premise. All eight fresh endpoint checks used standard axioms. The previously verified separate dimension packages remain the source of the all-dimensional mathematical classification; their single-environment unconditional import assembly is not yet complete.


[Native case replay and exact endpoint index](steinerberger-28-classification-review/) records all historical dimension-specific theorems, fixed source revisions, exact reproducibility commands and the eleven source-only assembly/hash/import-order audits. These source-only dry-runs are not new Lean kernel replays. The index also identifies the historical certificate-witness metaprogram, whose proof is checked by the kernel (`decide +kernel`), rather than implying that every historical file excludes the `unsafe` token.

[UnitSharpIsometry](steinerberger-28-all-dimension-assembly/UnitSharpIsometry.lean) and [UnitSharpCompleted](steinerberger-28-all-dimension-assembly/UnitSharpCompleted.lean) independently replayed seven standard-axiom endpoints: equal-dimensional actual infima are identical and completing Lebesgue measurability does not alter the infimum, both without a classification premise. The positive finite attained coefficient and scaling at all volumes follow from the explicitly stated unit-volume canonical classification.


## R51: one-volume to all-volume exact completed-measurable interface

[Four further independently source-replayed modules](steinerberger-28-all-dimension-assembly/#r51-single-unit-volume-to-all-volume-completed-measurable-main-interface) transport the entire actual optimal-shape/equality orbit under dilation, give the full completed-Lebesgue sharp-value/classification theorem conditional on the actual unit-volume canonical classification, and establish the unconditional exact rank-one infimum v²/18. The 20 baseline sources were freshly strictly replayed; all nine new endpoint checks use standard axioms. The remaining task is the actual native all-dimension unit-volume dispatch; no one-environment unconditional theorem is claimed here.

[CompletedMainLine](steinerberger-28-all-dimension-assembly/CompletedMainLine.lean) is the actual fully connected, unconditional completed-measurable rank-one theorem: physical volume v, attained interval/ball radius v/2, literal sharp value v²/18, and full equality iff a.e. translated ball. Both independently replayed endpoints use standard axioms.


[Actual d≥33 canonical assembly](steinerberger-28-ge33-assembly/) now imports the native classification directly, with no native-case hypothesis. Nine original sources cold-replayed (152 standard axiom endpoints), and the new actual common Borel adapter separately independently source-replayed. The completed all-volume paper-main specialization has also passed independent exact strict replay: actual unconditional rank ≥33 completed-Lebesgue sharp infimum, positive coefficient and exact scaling, attained positive-hole shell and equality iff translated shell a.e., no convex representative. All three new endpoints use standard axioms. The all-dimensional import assembly is still pending.


### R52: actual open and connected optimal domains

[CanonicalOpenDomains](steinerberger-28-all-dimension-assembly/CanonicalOpenDomains.lean) independently verifies that the canonical open ball/annulus has the same actual Lebesgue uniform law as its closed shell, is path connected in the required dimension, and attains the same sharp extended variance against every completed-measurable competitor. The final attainment statement assumes the actual canonical shape classification, already available in separate native dimension branches; four fresh endpoint checks use standard axioms. This directly addresses the original problem's domain scope without claiming that the full single-environment dimensional import is complete.

[CanonicalDomainInfimum](steinerberger-28-all-dimension-assembly/CanonicalDomainInfimum.lean) independently verifies the literal open-connected-domain infimum equals the completed-Lebesgue infimum and is attained at every positive finite physical volume, conditional on actual canonical Borel classification. The one fresh strict check uses standard axioms.

### R53: interchangeable low-even scalar replay

The [grouped six/eight-dimensional scalar certificates](steinerberger-28-low-even-grouped/) preserve the original proof bodies in two grouped modules. Fresh independent replay of both groups passed 69 explicit standard-axiom checks, including the exact stationary roots and brackets. This is a reproducibility improvement for the native scalar branches, not a new proof of full low-even geometric classification or the unconditional all-dimensional assembly.

### R54: native planar and middle-odd assembly

The [rank-two native canonical interface](steinerberger-28-planar-native/) is independently replayed in full: nine namespaced exact proof slices plus the new ambient adapter, 55 standard-axiom checkpoints. The [middle odd canonical interface](steinerberger-28-middle-odd-assembly/) has passed both author and independent strict replay at its exact source, and brings odd ranks 13–31 into the common optimizer assertion. Both are unconditional in their stated dimension ranges. Original exact sharp-ratio/value results remain in their separate native packages; the remaining all-dimension assembly is not asserted complete.

The [all-odd canonical native bridge](steinerberger-28-all-odd-assembly/) now combines the smaller odd ranks 5–11 and middle odd ranks 13–31 in one actual common assertion, for each positive finite volume and arbitrary Borel competitors, with a canonical positive-hole shell, classification and no convex representative. The exact grouped file passed separate author and independent strict compilation, with four standard-axiom endpoints. Thus the odd-rank native branch is assembled for all odd d=5,7,…,31. The even-rank and remaining low-rank connections, and the unconditional global assembly, are separate work.

The [literal completed measurable planar main theorem](steinerberger-28-planar-completed/) now gives the explicit coefficient `c₂=(1-(128/(45π))²)/π`, exact value at every physical area, canonical disk radius and equality iff translated disk, for every rank-two ambient and all completed measurable competitors. Seven new endpoint checks independently passed with standard axioms only. This is the completed-measurability and value bridge of the previous native planar theorem, not a first-discovery claim.

### R55: literal original-domain and completed-measurable theorem in all odd ranks 5–31

The [actual all-odd completed and open-domain optimizer theorem](steinerberger-28-all-odd-completed/) gives the positive sharp coefficient as the literal unit-volume infimum, exact attained scaling at all volumes, complete equality and no convex representative, and equality of the literal open connected and completed-measurable infima with actual attainment. Three exact endpoints passed separate strict author and independent compilation. This integrates the already public original odd case proofs; the full single all-dimension theorem remains under assembly.

### R56: rank-three native optimizer assembly

The [rank-three canonical native interface](steinerberger-28-three-native/) has passed strict author and independent source-first replay in all five modules (38 standard-axiom checkpoints). The actual sharp Borel value in every real Euclidean rank-three ambient of positive finite volume v is `(174/1225)*(3/(4*pi))^(2/3)*v^(2/3)`, attained by the ball with equality precisely up to translation and null sets. The native exact coefficient and unrestricted Borel comparison, and the arbitrary-ambient common shape adapter, are separately included. This is a reproducibility and native-interface improvement of the earlier public three-dimensional theorem; no priority or whole single-theorem claim.

The [native middle-even canonical optimizer bridge](steinerberger-28-middle-even-assembly/) is now independently strictly verified for every even rank 10–32. Exact historical geometry proof bodies and the common ambient adapter are grouped without changing their mathematical content. The actual fixed-volume shell optimizer, its equality/classification, and the native certified ratio and value are included. The fresh independent replay used only verified predecessor artifacts and no author group object. Full source-only reconstruction is verified; the separate small-even 6/8 native adapter and the combined all-d theorem are not claimed by this package.

The [small-even native optimizer assembly (ranks 6 and 8)](steinerberger-28-low-even-assembly/) supplies the corrected scalar bridge, high-ratio cutoff, and actual canonical shell classification at any positive finite Borel volume. Each of the three modules passed separate strict author and independent compilation (21 standard-axiom checkpoints); all corresponding compiled-object hashes match. The source-only 40-module reconstruction was tested without claiming a complete cold kernel replay of the combined package. Together with the middle-even package this completes the independently checked grouped even-rank native bridges. The combined all-dimension endpoint and its complete cold replay are separate work.

### R58: extension of the even-dimensional stationary-function analysis

The [verified stationary-function refinement](steinerberger-28-even-stationary-refinement/) gives an unconditional exact scalar product inequality throughout the high-radius-ratio region in every even dimension 6–32, based on the finite rational certificates and generic radial antitonicity. It also extends the genuine six-dimensional station function's unique-root interval to [0, 4/5], including positivity on the added [3/4, 4/5]. Eight exact new modules passed author and separate strict kernel replay (20 standard-axiom checkpoints); the source-only 11-module reconstruction and retained 66-report audit pass. These are verified components of a stronger full-interval stationary uniqueness theorem, not a claim that the actual geometric exclusion has been completely assembled in these files. The already verified unrestricted all-dimensional minimizing shape and sharp value remain unchanged.

The [full-interval even stationary theorem](steinerberger-28-even-full-stationary/) now completes this refinement: for every even dimension 6–32, the actual infinite-series station function has exactly one zero in the entire open ratio interval (0,1). The actual positive chain-rule factor links its zeros and positive sign to the derivative of the normalized shell variance, and the high-ratio derivative is strictly positive without an unproved comparison premise. All five new source modules were separately strictly replayed (17 standard-axiom reports), with matching author and independent compiled-object hashes. The exact retained 53-source closure and 508 reports are audited; a fresh cold rebuild of this additional 53-source companion has not yet been executed. This does not claim a simple root or change the original globally minimizing shape theorem.
