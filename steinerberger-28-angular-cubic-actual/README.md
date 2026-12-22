# Steinerberger §28: the cubic angular estimate for two sphere directions

Let C be the inner product of two independently sampled uniform sphere
directions in real dimension d >= 3 (n+1 in Lean), and let
m = E[sqrt(1 - B C)] for |B| <= 1. This package proves
E[C^8] = 105 / (d (d+2) (d+4) (d+6)). Put

    p = 1 - B^2/(8d) - 15 B^4/(128d(d+2))
          - 315 B^6/(1024d(d+2)(d+4)).
    E = 105 B^8/(4d(d+2)(d+4)(d+6)).

The actual angular mean satisfies 0 <= p-m <= E. The angular variance
factor consequently satisfies 0 <= (1-m^2)-(1-p^2) <= 2E.

Lean endpoints in [ActualAngleCubicVariance.lean](ActualAngleCubicVariance.lean):
`ActualSphereAngle.angleLaw_eighth`, `angular_factor_mean_cubic`, and
`angular_variance_from_cubic_mean`. This is an angular result, not a
third-order expansion for the variance of a full shell, and does not give
an asymptotic formula for an optimizing shell.

For two fixed positive radii r,s, [FixedRadiiCubic.lean](FixedRadiiCubic.lean)
instantiates the approximation for the actual mean distance between
independent points on the two concentric spheres. Both the approximation
and the error are multiplied by sqrt(r^2+s^2). This still does not
integrate over the shell's radii.

[IntegratedCubicMean.lean](IntegratedCubicMean.lean) also gives a
standalone theorem transferring a uniform pointwise approximation of a
mean to its squared weighted integral. It is conditional on the supplied
weight and pointwise approximation and does not build the radial law.

## Replay

Lean 4.33.1; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
In this directory run `lake update && lake exe cache get`, then
`sh replay.sh`. The script assembles and checks the explicitly hashed
source closure from this checkout; it compiles fresh project oleans and
uses warnings as errors. The checked endpoints depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

Lean sources MIT; this explanation CC BY 4.0. AI assisted the proof and
formalization. Independent replay is not peer review. This work relates
to [Steinerberger's distance variance problem](https://faculty.washington.edu/steinerb/openproblems.pdf).

## Integrating the actual shell mean (positive inner radius)

[ShellRadialCubic.lean](ShellRadialCubic.lean) proves
`VarianceRadialError.shell_mean_cubic_error`. For d >= 3 and u > 0,
let M be the actual mean distance of two independent uniform points of
the shell with volume coordinates [u,u+1]. Let P be the integral of the
fixed-radii cubic mean approximation over both volume coordinates. With
R = (u+1)^(1/d),

    0 <= P-M <= 105 R / (2 d(d+2)(d+4)(d+6)).

The denominator cutoff in the approximation is inactive on the
integration window. The estimate is O(d^-4) for bounded u. It does not
include u=0 or evaluate the resulting polynomial integrals.

## Approximating the actual shell variance (positive inner radius)

[ShellVarianceCubic.lean](ShellVarianceCubic.lean) proves
`VarianceRadialError.shell_variance_cubic_error` for d >= 3 and u > 0.
For the same independent uniform X,Y in the solid shell, retain the
exact squared-distance moment and define A = E[||X-Y||^2] - P^2. Then

    0 <= Var(||X-Y||) - A <= 210 R^2 / (d(d+2)(d+4)(d+6)).

The proof uses 0 <= M <= P <= 2R and the identity
`Var(||X-Y||) - A = (P-M)(P+M)`. This bounds the remainder for a
solid-shell variance approximation; it does not evaluate A, include
the zero-inner-radius case, or establish an optimized asymptotic.

## Exact squared-distance moment

[ShellSecondMoment.lean](ShellSecondMoment.lean) evaluates the
squared-distance moment in the volume coordinates. For u >= 0,

    E[||X-Y||^2] = 2 ((u+1)^(1+2/d) - u^(1+2/d)) / (1+2/d).

This follows from centering, which cancels the mixed term, and from
integrating the squared radius against the uniform volume coordinate.
The second moment formula includes u=0 (the ball). The theorem
`shell_variance_cubic_error_explicit_second` substitutes it into the
variance estimate above, whose separate condition u>0 is unchanged.
The double integral P of the mean approximation is not evaluated here.

## Including the solid ball

[ShellBallCompanion.lean](ShellBallCompanion.lean) extends the same
one-sided variance estimate with explicit second moment to **all
u >= 0** in d >= 3. In particular, u=0 gives a ball of radius one,
with exact squared-distance expectation 2d/(d+2) and upper error
210/(d(d+2)(d+4)(d+6)).

The cutoff in the cubic mean can vanish with both radii at zero.
[ShellKernelBoundary.lean](ShellKernelBoundary.lean) proves continuity
even there: the angular ratio is bounded by one in absolute value,
and the prefactor tends to zero. Shifting both volume integrations
to [0,1] gives continuity down to u=0. The double integral for the
approximate mean remains unevaluated. Neither an asymptotic expansion
of the optimized value nor a result about optimizers is proved here.

## Relative logarithmic coordinates

For v,w in (u,u+1], put x=-log((u+1)/v)/d and
y=-log((u+1)/w)/d. The two radii are R exp(x), R exp(y),
and the angular argument is 1/cosh(x-y). The approximation
kernel is therefore

    R sqrt(exp(2x) + exp(2y)) cubic(d, 1/cosh(x-y)).

[ShellLogKernel.lean](ShellLogKernel.lean) proves the pointwise
identity, including cancellation of the cutoff on the volume
window. [ShellLogIntegral.lean](ShellLogIntegral.lean) substitutes
it into both volume integrals, and proves the same actual-variance
error bound in the resulting representation, including the ball.
This is a change of variables in the integrand, not yet an evaluation
of radial log moments or an expansion of the optimized value.

## Exact first radial logarithmic moment

[ShellLogFirstMoment.lean](ShellLogFirstMoment.lean) evaluates
the first moment of log((u+1)/v) over the unit-width volume
window [u,u+1], for every u >= 0:

    1 + u (log u - log(u+1)).

At u=0 the integral is exactly 1. The exact module was independently
source-reviewed and strictly replayed in Lean with only the standard
axioms. Higher radial moments, and hence the optimized variance
asymptotic, are not established by this module.

## Recurrence for positive-hole shells

[ShellLogMomentRec.lean](ShellLogMomentRec.lean) proves, for
every u > 0 and every natural k, the exact recurrence

    J_(k+1) = (k+1) J_k - u log((u+1)/u)^(k+1),

where J_k integrates the kth power of the relative logarithm
over the shell volume window. Both derivative and integral
identities were independently source-reviewed and strictly
replayed, with only the standard axioms. The recurrence excludes
u=0; the first moment above covers that endpoint.

## Ball endpoint and uniform bound

[ShellLogBallMoments.lean](ShellLogBallMoments.lean) computes
the actual ball logarithmic volume-radius moments, J_k(0)=k!,
using the exponential change of variable and the Gamma integral.
[ShellLogMomentBounds.lean](ShellLogMomentBounds.lean) combines
the recurrence and ball endpoint to obtain 0 <= J_k(u) <= k!
for all u >= 0 and all natural k. Thus bounds on the logarithmic
radial moments need no restriction on the hole-volume parameter.
These results alone do not evaluate the full variance kernel
or optimize its high-dimensional expansion.

## Uniform normalized squared-distance expansion

[ShellNormalizedSecondTaylor.lean](ShellNormalizedSecondTaylor.lean)
proves a one-sided quadratic exponential approximation under the
actual radial-volume measure, then connects it to the actual iid
shell squared-distance moment. For dimension d >= 1, u >= 0,
and outer radius R=(u+1)^(1/d), it shows

    0 <= [1 - 2 J_1/d + 2 J_2/d^2] - E||X-Y||^2/(2 R^2)
       <= 8/d^3.

The bound is uniform over all shell-volume parameters including
the solid ball. This is an actual squared-distance moment result,
not the mean-distance or full variance asymptotic. The exact
7905-byte source was independently source-reviewed and strictly
replayed; all four checkpoints use only the standard axioms.

## Integrated quadratic approximation of the cubic angular kernel

[ShellMeanIntegral.lean](ShellMeanIntegral.lean) develops the uniform
pointwise expansion of the normalized cubic angular kernel and its
integration under a general iid probability law. For t in [0,1],
nonnegative logarithmic radii L with integrable powers through three,
moments J_k between zero and k! (k=1,2,3), and the stated cubic-kernel
integrability, the integrated cubic kernel differs from

    1 - t*(J_1+1/8)
      + t^2*(3*J_2/4-J_1^2/4+J_1/8-15/128)

by at most 68*t^3. The source includes the uniform pointwise remainder,
the angular contrast expansion and the iid product-moment argument.
It is an abstract integrated cubic-kernel estimate. Linking these
hypotheses to the actual shell mean, including the solid ball, and
combining with the actual angular remainder and second-distance
moment remain separate tasks; this is not yet a geometric variance
or optimal-shell asymptotic.

The exact 21136-byte source (SHA-256
691455d019636bb74d609356f3c597d364ad012327cd8ef85703acc725bcf0e8)
passed strict author and independent source-first mathematical replay;
all seven printed checkpoints use only the standard axioms.

## Unit-width volume-window instance

[ShellMeanProduct.lean](ShellMeanProduct.lean) contains the same
pointwise normalization ingredient as the first part of the standalone
joined mean module. [ShellMeanWindow.lean](ShellMeanWindow.lean)
imports it and proves the integrated estimate and integrability
for a width-one Lebesgue volume window, for measurable nonnegative
L on that window with the required moments. This preserves the
explicit 68*t^3 remainder while removing the separate kernel
integrability assumption for the window instance.
The actual relative-log specialization, angular-to-mean bridge and
geometric variance expansion are still separate. These modules
each passed exact independent strict replay, with the product
dependency rebuilt independently. Do not co-import the standalone
ShellMeanIntegral module with this modular pair (overlapping
declarations); replay checks them as separate modules.

## Actual high-dimensional mean, variance and optimized value

The next modules complete the actual (rather than abstract angular)
mean expansion for every dimension d>=3 and every inner
volume-coordinate parameter u>=0, including the solid ball.
Use t=1/d, R=(1+u)^(1/d) and logarithmic moments
J_k(u)=integral_u^(u+1) log((1+u)/v)^k dv.

- [ShellCubicLogTaylor.lean](ShellCubicLogTaylor.lean) and
  [ShellMeanActualWindow.lean](ShellMeanActualWindow.lean) connect
  the actual shell cubic kernel to the relative-log volume window.
- [ShellMeanBallCompanion.lean](ShellMeanBallCompanion.lean) extends
  the one-sided true mean/cubic comparison to u=0 by continuity.
- [ShellMeanActualTaylor.lean](ShellMeanActualTaylor.lean) verifies
  the actual normalized iid mean-distance expansion with error
  <=100 t^3 around
  1-t(J1+1/8)+t²(3J2/4-J1²/4+J1/8-15/128).
- [VarianceSecondAlgebra.lean](VarianceSecondAlgebra.lean) and
  [ShellVarianceActualTaylor.lean](ShellVarianceActualTaylor.lean)
  prove the actual normalized variance satisfies

      |V_d(u)/R² - [t/2+t²(J2-J1²-J1+7/16)]| <= 1440 t³.

  This bound is uniform in u>=0, not only over bounded holes.

[ShellHighDimScalar.lean](ShellHighDimScalar.lean),
[ShellHighDimCoefficient.lean](ShellHighDimCoefficient.lean), and
[ShellHighDimCoefficientContinuity.lean](ShellHighDimCoefficientContinuity.lean)
solve the actual scalar coefficient
c(u)=log(1+u)+J2-J1²-J1+7/16 on u>=0. It is continuous, tends
to infinity, and has a unique positive minimizing parameter
u*=(exp(2r)-1)^(-1), with r>0 the unique solution r*coth(r)=3/2.
The minimum is c*=r²-log(2 sinh r)-5/16, strictly below c(0)=7/16.

[ShellVarianceLocalization.lean](ShellVarianceLocalization.lean)
proves that every shell competitive with the ball in d>=1440
has log(1+u)<=10. [ShellVarianceScaleTaylor.lean](ShellVarianceScaleTaylor.lean)
then proves the uniform *unnormalized* shell expansion on that
compact parameter range, error <=5000 t³ around t/2+c(u)t².
[ShellVarianceOptimalValue.lean](ShellVarianceOptimalValue.lean)
uses the competitive bound and scalar minimizer to prove

    |inf_{u>=0} V_d(u) - [1/(2d)+c*/d²]| <= 5000/d³, d>=1440.

[ShellVarianceBorelOptimal.lean](ShellVarianceBorelOptimal.lean)
links this exact optimized value to the attained minimum extended
pair-distance variance over ALL measurable sets whose Euclidean volume
equals the volume of the unit ball. It uses the prior exact global
positive-hole shell minimizer theorem; the minimizing shell has
positive inner parameter, and the inequality includes competitors
with infinite variance. This is not merely an upper bound or a
restricted radial ansatz. The normalization is unit-ball volume;
arbitrary physical volume uses homogeneity by squared length in the
mathematics, and is a distinct formal wrapper.

All these new modules and their exact donor dependency closure
were independently rebuilt/replayed strictly (warnings as errors)
with source-first scope review and standard axioms only. No numerical
optimality of the coarse error constants is claimed.

## Actual optimizing shell parameters and radius ratio

[ShellVarianceOptimizerRadius.lean](ShellVarianceOptimizerRadius.lean)
proves convergence of every sequence of eventually globally minimizing
actual shells to the unique positive parameter u*. It also proves
parameter convergence for competitive near-minimizers with objective
gap o(d^-2) relative to the scalar minimizing parameter's actual
shell. The compactness and separation argument uses the actual uniform
variance estimates, not an assumed convergence of parameters.

For these exact shell optimizer sequences the inner-to-outer radius
ratio satisfies

    d*(1-a_d/R_d) -> 2*r,
    a_d/R_d = 1 - 2*r/d + o(1/d).

This does not assert a stronger O(d^-2) ratio remainder or a rate
for parameter convergence. The exact joined source passed seven
standard-axiom checks in independent strict replay.

## Arbitrary positive finite volume: actual global optimum

[ShellVarianceArbitraryVolume.lean](ShellVarianceArbitraryVolume.lean)
formalizes the positive dilation of uniform measures, Haar volume,
and extended pair-distance variance, including infinite-moment
competitors. It transfers the normalized Borel theorem to
**every positive finite prescribed volume v**. Write

rho = (v/|B_d|)^(1/d) for the radius of a ball of that volume
(the file uses the positive real root of the volume ratio);
the actual attained optimum is exactly rho² times the normalized
shell infimum, attained by a positive-inner-radius shell for d>=5.

For d>=1440 it proves the actual optimized value bound

    |V_min(d,v) - rho²*(1/(2d)+c*/d²)| <= 5000*rho²/d³,

where rho=(v/|B_d|)^(1/d) and c*=z²−log(2 sinh z)−5/16,
with z>0 the unique solution z coth z=3/2.
The bound is not limited to fixed bounded radial competitors.
It covers all measurable sets of the prescribed volume; infinite
variance competitors cannot improve the finite attained value.

The exact 10798-byte source (SHA-256 82b9cb6d64295e6396f2383f4f4c3fed08d2938adf985c8697d0f0567012df13)
passed author and separate independent source-first strict replay,
all eight endpoints standard axioms. No numerical sharpness for
the explicit 5000 error constant is asserted.

[ShellHighDimQuadraticGrowth.lean](ShellHighDimQuadraticGrowth.lean)
proves local quadratic growth of the actual scalar hyperbolic
coefficient about its unique positive minimizer: some k>0 satisfies
c(z)-c(r) >= k*(z-r)^2 for z in [r/2,2r]. The exact independently
replayed lemma is a scalar stability result; finite-dimensional
optimizer rates use additional geometric estimates.

[ShellVarianceOptimizerRate.lean](ShellVarianceOptimizerRate.lean)
combines this quadratic scalar stability with the explicit objective
gap and the earlier actual parameter convergence. For eventual
exact globally minimizing shell sequences, both the logarithmic
parameter z_d and inner-volume parameter u_d satisfy a squared-error
bound C/d for some finite C>0: in particular their distance from
their limits is O(d^(-1/2)). The constant is existential, and this
does not assert a faster O(d^-1) parameter rate or finite-d
uniqueness. Exact independent strict replay passed.

[ShellVarianceRadiusRate.lean](ShellVarianceRadiusRate.lean) gives a
further exact optimizer consequence: for any eventual exact global
shell minimizer sequence, the squared normalized radius-gap error
[d(1-a_d/R_d)-2z]^2 is bounded by C/d eventually, for some C>0.
Equivalently the squared error in
a_d/R_d = 1-2z/d is bounded by C/d³. In ordinary asymptotic notation,

    a_d/R_d = 1 - 2z/d + O(d^(-3/2)).

No stronger O(d^-2) remainder or finite-d uniqueness is asserted.
Both checks passed exact source-first independent strict replay.

## Actual angular Taylor remainder: global Lipschitz control

[AngularDerivativeActual.lean](AngularDerivativeActual.lean) proves
a pointwise derivative cancellation specific to the true contrast
a=sech(z). For the symmetric square-root mean
phi(w)=(sqrt(1+w)+sqrt(1-w))/2 and its degree-six Taylor polynomial
P(w)=1-w²/8-5w⁴/128-21w⁶/1024, the error

    R(z,c) = phi(sech(z)c)-P(sech(z)c)

satisfies |R(x,c)-R(y,c)| <= 2 |c|^8 |x-y| for all real x,y and
|c|<=1, including the endpoints by continuity. The derivative
singularity is canceled by the derivative of the hyperbolic contrast.

Integrating against the actual spherical angle law in every d>=3,
the difference between the true angular square-root mean and its
cubic (in the even moments) approximation is globally Lipschitz
in z with explicit constant

    210 / [d(d+2)(d+4)(d+6)].

The exact eighth moment gives this constant. This is a genuine
angular integral theorem, not a density-shift or purely scalar
assumption; the full improved optimizer rate needs additional
radial and variance estimates. Exact independent strict replay
passed all nine standard-axiom checkpoints.

## Cubic radial-mean Taylor remainder: scaled logarithmic box

[RadialDerivative.lean](RadialDerivative.lean) proves a first
partial derivative residual bound for the explicit normalized
cubic mean kernel K(t,a,b) minus its quadratic Taylor polynomial.
For a,b>=0, s=a+b<=1/2, and 0<=t<=1, its absolute derivative
in a is bounded by 12(s²+t s+t²). Symmetry gives the other
coordinate. In particular for L,L',M,M' in [0,B] and tB<=1/4,
the residual at (tL,tM) is Lipschitz with bound

    12(4B²+2B+1)t³ (|L-L'|+|M-M'|).

The analogous squared-radius residual for exp(-2tL) has
Lipschitz constant 4B²t³. These are pointwise normalized
radial kernel estimates; integrating the compact positive
volume window and applying outer scaling are separate steps.
All eleven independent strict replay checkpoints standard axioms.

## Conditional improved optimizer rate

[ShellLinearRateBridge.lean](ShellLinearRateBridge.lean) proves
that an O(d^-3) Lipschitz error bound for the actual variance
remainder between an eventual exact shell minimizer u_d and
the limiting volume parameter u_* is sufficient to improve the
existing d^-1/2 parameter rate to d^-1 for both u_d and the
logarithmic parameter z_d. The precise assumption is

    |R_d(u_d)-R_d(u_*)| <= K d^-3 |u_d-u_*|,

where R_d(u)=actualShellVariance(d,u)-[1/(2d)+c(u)/d²].
Local scalar quadratic growth and the inverse parameter map's
Lipschitz property convert comparison of the two objective
values to the linear rate. The Lean theorem is explicitly
conditional; the earlier uniform value bound is not enough to
deduce the premise. Exact independent strict replay passed
both standard-axiom checkpoints.

## Actual fixed-volume-window normalized moment residual bounds

[ShellActualResidualLipschitz.lean](ShellActualResidualLipschitz.lean)
now integrates the preceding pointwise bounds against the actual
radial volume-window distributions. For u,v>=epsilon>0, B=1/epsilon
and t=1/d, the relative logarithm in the fixed unit window is
nonnegative, bounded by B, and Lipschitz with constant 2B.
Consequently J1,J2 are Lipschitz with constants 2B,4B².

The true normalized mean-distance Taylor error (relative to
the exact quadratic expression) satisfies, for d>=3,tB<=1/4,

    |e_M(u)-e_M(v)| <= [12(4B²+2B+1)+300] 4B t³ |u-v|.

The analogous true normalized squared-distance moment error
satisfies |e_S(u)-e_S(v)| <= 8B³ t³ |u-v|
without the additional tB/d condition. Both statements are
actual moment integrals, not surrogate radial kernels or
unproved numerical premises. The sixteen exact checkpoints
passed independent strict replay only with standard axioms.

The outstanding step towards the unconditional O(1/d)
optimizer parameter rate is combining these residuals through
the variance algebra and non-normalized outer-radius scale.
This module alone does not assert the final optimizer rate.

## Actual optimal parameter and radius-ratio linear rates (final)

[ShellActualRemainderLipschitz.lean](ShellActualRemainderLipschitz.lean)
completes the previously pending outer-radius scaling and variance
algebra. On each compact positive parameter interval [epsilon,U],
there exist K>0 and N such that for all n>=N, d=n+1, and
u,v in that interval, the remainder of the true, unnormalized
shell variance after its first two high-dimensional terms satisfies

    |R_d(u)-R_d(v)| <= K d^-3 |u-v|,
    R_d(u)=V_d(u)-[1/(2d)+c(u)/d²].

The proof expands 2(S-M²) with the real normalized first and
second distance moments S,M, then multiplies by the exact
outer-radius square exp(2t log(u+1)). It uses actual normalized
moment remainder bounds, not a postulated derivative of the
geometric optimizer.

[ShellRadiusLinearBridge.lean](ShellRadiusLinearBridge.lean) gives
the exact radius-ratio transfer once the logarithmic parameter
has a linear error bound.

**[ShellActualLinearRate.lean](ShellActualLinearRate.lean)**
discharges the conditional premise in the earlier parameter rate
bridge for every eventual sequence of exact minimizing shells.
Their known convergence to the unique positive limiting
parameter u_* puts them eventually in a fixed positive compact
interval on which the actual remainder theorem applies. The
actual logarithmic parameter z_d and volume parameter u_d satisfy

    |z_d-r| <= C/d,    |u_d-u_*| <= C'/d,

for some positive constants, where r>0 is the unique solution
r coth(r)=3/2 and u_*=(exp(2r)-1)^(-1). Their true inner and
outer radii satisfy

    a_d/R_d = 1 - 2r/d + O(d^-2),

with an eventual absolute inequality and existential constant
proved in Lean. These replace the earlier d^-1/2 parameter
and d^-3/2 radius-ratio rates for the same exact minimizer
sequences. The fixed-volume scaling does not change the ratio.
No claim of an explicit best rate constant, uniqueness for
all finite dimensions, or a convex-class optimum is made.

All three final exact modules passed separate source-first
mathematical audit and strict identical-source independent
replay with standard axioms only.

## Third-order actual moment coefficients and optimizer transfer

Set t=1/d, d=n+1, J_k(u)=∫_u^{u+1} log((u+1)/v)^k dv,
R=(u+1)^(1/d), for u>0. The new
[ShellMeanThirdTaylor.lean](ShellMeanThirdTaylor.lean) proves for any
positive lower bound epsilon, uniformly for u>=epsilon and all
sufficiently large d, the **actual** normalized mean distance
M=E|X-Y|/(sqrt(2) R) has expansion

    M = 1 - (J1+1/8)t
        + (3 J2/4 - J1²/4 + J1/8 - 15/128)t²
        + (-7 J3/24 + J1 J2/8 + 5 J2/32 - 7 J1²/32
           + 15 J1/128 - 75/1024)t³ + O_epsilon(t⁴).

[ShellSecondThirdTaylor.lean](ShellSecondThirdTaylor.lean) establishes
the actual normalized squared moment S=E|X-Y|²/(2R²), for d>=2/epsilon,

    |S - (1 - 2 J1 t + 2 J2 t² - 4 J3 t³/3)| <= 48 epsilon^-4 t⁴.

[ShellThirdVarianceAlgebra.lean](ShellThirdVarianceAlgebra.lean) proves
the exact coefficient identities and explicit fourth-order remainder
transfer for normalized variance 2(S-M²) and outer-radius scaling.
The normalized third coefficient is

    b0 = -J1³ + 5 J1²/4 + 5 J1 J2/2 - 7 J1/8 - J2/4 - 3 J3/2 + 15/64.

With c0=J2-J1²-J1+7/16 and L=log(u+1), the unnormalized third coefficient
is b0+2 L c0+L². **[ShellThirdOptimalBridge.lean](ShellThirdOptimalBridge.lean)**
proves that this coefficient is locally Lipschitz on positive u, and
that a uniform actual third-order variance expansion near the limiting
positive u_* implies the same optimized expansion at u_* with a
fourth-order error for eventual exact minimizing shell sequences. It
uses the existing unconditional O(d^-1) parameter-rate theorem, and
compares both directions against the exact competitor u_*. This last
step has the uniform third-order variance expansion as an explicit
premise; it does not by itself prove that expansion, the final global
third-order optimum, or the singular ball endpoint u=0.

These exact four modules passed independent strict replays and
source-first reviews, using only the three standard axioms.

## Actual unnormalized compact third-order variance and root coefficient

[ShellActualThirdVarianceTaylor.lean](ShellActualThirdVarianceTaylor.lean)
now discharges the actual moment/outer-scale analytic work. For every
positive compact parameter interval [epsilon,U] there are K>0 and N
such that for all d=n+1 with n>=N and u in that interval,

    |V_d(u) - [1/(2d)+c(u)/d²+b(u)/d³]| <= K/d⁴,

where V_d is the actual unnormalized pair-distance variance, c is the
previous actual second coefficient and b=b0+2Lc0+L² as above. This uses
both actual cubic moment expansions, not a model approximation.
[ShellThirdRootCoefficient.lean](ShellThirdRootCoefficient.lean) gives
the exact closed value at u_*=(exp(2r)-1)^(-1), r coth r=3/2:

    b(u_*) = H²-2H r²+5H/8-15r²/4+455/64,
    H = log(2 sinh r).

Both exact modules passed independent source-first review and strict
Lean replay with standard axioms. The compact actual expansion and
conditional minimizing-shell transfer are now separately proved;
the final single unconditional arbitrary-volume Borel third-order
endpoint remains to be assembled and independently replayed. No ball
endpoint u=0 or explicit best remainder constant is asserted.

## Final actual unrestricted optimum: explicit third order

**[ShellThirdGlobalOptimal.lean](ShellThirdGlobalOptimal.lean)** now
establishes the actual attained unrestricted minimum over every
Borel region of prescribed positive finite volume v in Euclidean
dimension d=n+1 (including infinite second moment competitors). With
ρ=(v/ω_d)^(1/d), r>0 the unique solution r coth r=3/2, and H=log(2sinh r),
there exist C>0 and N such that for d≥N+1 and every v,

    |V_min(d,v) - ρ²[1/(2d)+(r²-H-5/16)/d²
                    +(H²-2H r²+5H/8-15r²/4+455/64)/d³]|
       <= C ρ²/d⁴.

The minimizing shell in this theorem is actual, measurable, has the
prescribed volume and positive inner radius, and beats every equal-volume
Borel competitor in the extended variance ordering. C,N are uniform in
v. It combines the independently verified actual positive-compact third
expansion, exact root coefficient, actual optimizer convergence,
[ShellThirdBorelBridge.lean](ShellThirdBorelBridge.lean) and exact volume
scaling. The separate actual parameter result gives
r_d=r+O(d^-1) and inner/outer radius ratio 1-2r/d+O(d^-2).
Both final exact modules passed independent strict source-first checks
and Lean replay with all five checkpoints using only standard axioms.
No explicit numerical fourth-order constant or global all-minimizer
classification follows from this asymptotic wrapper alone; see the
separate geometric classification/uniqueness packages. Earlier matching
second-order coefficients in fixed bounded radial-profile work (Antoine
Lavault, Hexagon 2612.04687v1, Theorem 5) are acknowledged; this is the
third-order expansion of the actual attained unrestricted optimum.

## Conditional optimizer displacement at the next order

[ShellShiftPerturbation.lean](ShellShiftPerturbation.lean) gives a
general local minimizer comparison with t>0 tending to zero. Assume a
second coefficient c with local expansion c(r+h)=c(r)+a h²+o(h²)
where a>0, a third coefficient b with local expansion
b(r+h)=b(r)+β h+o(h), a minimizing parameter within O(t) of r, and a
residual difference bound of the form K t⁴ |x-y| in a fixed local window.
Comparing with r−β t/(2a) proves that the displacement divided by t
converges to −β/(2a). The module also provides local Taylor lemmas
and algebraic slope/curvature identities at the critical root.
The six checkpoints passed independent exact strict Lean replay
with the three standard axioms. This is a conditional scalar result:
the required Lipschitz bound for the actual third-order shell remainder
and actual derivative identifications are not concluded here. In
particular, this does not yet certify the next-order displacement of the
actual minimizing shell parameter.

## Actual second-moment residual regularity and scalar third coefficient

[ShellShiftDerivativeComponents.lean](ShellShiftDerivativeComponents.lean)
proves the derivative of the explicit scalar third coefficient at the
stationary root, together with an actual normalized squared-distance
cubic Taylor residual difference bound. On positive shell-volume
parameters u,v ≥ ε, with the module's dimension and small-t hypotheses,
that normalized second-moment residual satisfies

    |residual(u) − residual(v)| ≤ 128 ε^(-4) t^4 |u − v|.

The proof differentiates the cubic remainder of exp(−2a), applies
the mean-value theorem on the scaled logarithmic window and integrates.
All eight checkpoints passed independent exact strict Lean replay.
The mean-distance residual and the combined unscaled variance remainder
must still be connected to the conditional displacement theorem; this
module alone does not establish the actual next-order optimizer shift.

## Conditional uniform Lipschitz transfer for cubic expansions

[ShellThirdLipschitzTransfer.lean](ShellThirdLipschitzTransfer.lean)
formalizes uniform boundedness and Lipschitz control of scaled
remainder families. It proves exact conditional polynomial
factorizations for normalized variance on replacing the first and
second moment expansions, and for the outer-radius multiplication.
Thus controlled scaled normalized-moment remainders and a controlled
scaled radius remainder imply a controlled scaled variance remainder.
The assumptions are abstract scalar inputs; actual shell identities
and the actual normalized-mean residual Lipschitz bound are not
asserted by this file. All three named endpoints passed independent
strict exact replay with only standard axioms.

## Actual next-order displacement of the optimizing shell

The mean-distance derivative and polynomial remainder estimates
[ShellMeanThirdDerivativeBounds.lean](ShellMeanThirdDerivativeBounds.lean),
[ShellMeanThirdPolynomialLipschitz.lean](ShellMeanThirdPolynomialLipschitz.lean),
and [ShellMeanThirdResidualLipschitz.lean](ShellMeanThirdResidualLipschitz.lean)
complete the actual normalized mean residual's Lipschitz bound.
[ShellActualThirdResidualLipschitz.lean](ShellActualThirdResidualLipschitz.lean)
then proves for the actual unscaled shell variance residual, on every
compact parameter interval [ε,U] with 0<ε≤U, eventually in dimension
d=n+1,

    |residual(u) − residual(v)| ≤ K d^(-4) |u−v|.

Here K is allowed to depend on the interval. This is not a bound
uniformly down to the solid-ball endpoint. It now supplies the
actual hypothesis needed for the previously conditional displacement
result.

[ShellActualOptimizerShift.lean](ShellActualOptimizerShift.lean)
proves a limit for every sequence u_n that eventually consists of
exact global minimizers of the actual shell-variance function over
u≥0. Let r>0 solve r coth(r)=3/2, z_n=parameter(u_n), and
u*=volumeParameter(r)=1/(exp(2r)−1). Define

    A = (9−4r²)(4r²−3)/(8r²),
    B = (3/2−r)(r²+3r/2−43/8−129/(16r)),
    h = −B/A.

Then d(z_n−r) → h.
[ShellActualRadiusVolumeShift.lean](ShellActualRadiusVolumeShift.lean)
proves the actual radius and volume-parameter consequences:

    d² (R_in/R_out − (1−2r/d)) → 2r²−2h,
    d(u_n−u*) → −2 exp(2r) h/(exp(2r)−1)².

These are conclusions for all eventual exact minimizing-shell
sequences, not independent existence or uniqueness statements.
They supplement the preceding attained unrestricted shell optimum
and its third-order minimum-value theorem.

All six exact source modules passed strict author compilation and
independent source re-elaboration, with warnings as errors and only
the standard axioms at the printed endpoints. The independent
replays used hash-matched compiled dependency caches where needed;
each of the six new source files was separately re-elaborated. The
closure manifest records a complete repeatable dependency order.

## The solid-ball endpoint and the actual cost of convexity to third order

[ShellGlobalThirdEnvelope.lean](ShellGlobalThirdEnvelope.lean) proves a
global log-kernel remainder bound without a small-log cutoff. Using
the sixth logarithmic moments of the uniform radial-volume coordinate,
[ShellGlobalThirdIntegral.lean](ShellGlobalThirdIntegral.lean) integrates
this bound and the angular approximation error, giving the actual
normalized mean-distance cubic Taylor estimate uniformly for every
nonnegative inner-volume parameter, including the solid ball.

[ShellGlobalThirdVariance.lean](ShellGlobalThirdVariance.lean) supplies
the actual normalized squared-distance moment expansion uniformly
for u≥0 and the actual unnormalized variance expansion on each fixed
compact parameter interval [0,U]. There is no assertion of uniformity
of the unnormalized expansion over unbounded u. For the solid unit
ball (d=n+1) in particular,

    V_ball(d) = 1/(2d) + 7/(16d²) − 313/(64d³) + O(d⁻⁴).

[ShellBallGapThirdTaylor.lean](ShellBallGapThirdTaylor.lean) compares
this actual ball value to the actual infimum over shell parameters.
With the stationary root r coth(r)=3/2, H=log(2 sinh r),

    c₂ = r²−H−5/16,
    c₃ = H²−2Hr²+5H/8−15r²/4+455/64,

the difference at the unit-ball volume has expansion

    V_ball(d) − V_inf(d)
      = (7/16−c₂)/d² + (−313/64−c₃)/d³ + O(d⁻⁴).

The preceding global shell theorem identifies the unrestricted
infimum, and the separate unconditional convex-class theorem for
d≥4 identifies the convex infimum with the ball. Thus this is the
actual convex-class versus unrestricted value difference at that
normalization in high dimension. The ordinary similarity law
multiplies the difference by (v/ω_d)^(2/d) at fixed volume v>0.
The new endpoint itself concerns the unit-ball-volume normalization.
The earlier positive compact Lipschitz remainder proof is separate;
no uniform derivative estimate at u=0 is asserted here.

All four new exact source files passed author strict compilation
and independent strict source re-elaboration, using hash-matched
dependency caches where needed. All printed theorem axiom checks
reported only the standard axioms. The full closure records the
replay order. This supplements the related radial-profile and ball
formula results of Lavault (Hexagon 2612.04687v1); no absolute
priority claim is made.

## Relative fourth-order improvement from optimizing the shell parameter

The appended exact endpoint in
[ShellActualOptimizerShift.lean](ShellActualOptimizerShift.lean),
`shell_minimizer_value_gain_limit`, uses the same assumptions as the
log-parameter displacement theorem: r>0 solves r coth(r)=3/2, and
u_n is eventually an exact global minimizer of the actual shell
variance over u≥0. Let u*=volumeParameter(r), and A,B be the
curvature and third-order slope defined in the displacement section.
Then with d=n+1,

    d⁴ [ V_d(u_n) − V_d(u*) ] → −B²/(2A).

Here V_d is the actual unit-ball-volume shell variance. This is the
relative fourth-order gain compared with using the fixed limiting
parameter u*, not an absolute fourth-order coefficient for V_d(u_n).
The proof cancels the common remainder by its actual O(d⁻⁴)
Lipschitz estimate and uses the previously certified next-order
parameter displacement.

The new joined source preserves the complete preceding optimizer
file as an exact byte prefix, appending the relative-gain theorem.
It passed strict author and independent exact source replay under
the intended module name; the existing dependent radius/volume
module was strictly replayed against the extended named module.
All printed checkpoints depend only on the standard axioms.

### Signs of the optimizer corrections

The independent modules [ShellActualShiftSign.lean](ShellActualShiftSign.lean)
and [ShellActualRadiusShiftSign.lean](ShellActualRadiusShiftSign.lean) give
eventual strict inequalities for any sequence of exact minimizing shells:
the logarithmic parameter exceeds its limiting root, the normalized inner
hole volume lies below its limiting value, and the inner-to-outer radius
ratio is below the first-order prediction 1−2r/d for all sufficiently large
dimensions d. These follow from the signed, previously proved displacement
limits (not from a numerical root approximation). Both exact modules passed
author and independent strict replay with the extended optimizer and
radius-volume modules under their intended names, using only standard axioms.
