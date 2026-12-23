# Exact two-shell second-moment deficit profile

Let E be a positive-dimensional finite-dimensional real inner-product
space, d its dimension, B the closed ball of radius R>0 centered at a,
and K a bounded measurable set of the same volume. Write
δ=Vol(B\K)/Vol(B). For the actual normalized radial second moment
Q(K)=E_{X uniform in K} dist(X,a)^2, the theorem in
[ConvexTwoShellProfileIndependent.lean](ConvexTwoShellProfileIndependent.lean)
proves

    Q(K)−Q(B) ≥ [d/(d+2)] R² [(1+δ)^(1+2/d)+(1−δ)^(1+2/d)−2].

The pointwise comparison exchanges equal masses across the two concentric
boundary radii. The theorem permits all bounded measurable K, not just
convex or centered sets; the center a is an arbitrary fixed point.

[ConvexTwoShellProfileAttainment.lean](ConvexTwoShellProfileAttainment.lean)
constructs an equal-volume bounded measurable set attaining this exact
deficit for every prescribed δ in [0,1]: its witness is an inner ball
together with a separate outer shell. This is sharpness for the radial
second-moment inequality, not for the actual two-point distance variance
or the convex class.

[ConvexTwoShellQuarticScalar.lean](ConvexTwoShellQuarticScalar.lean)
also proves for 1<k≤2 and 0≤δ≤1,

    (1+δ)^k+(1−δ)^k−2 ≥ k(k−1)δ²+k(k−1)(k−2)(k−3)δ⁴/12.

For k=1+2/d this refines the quadratic profile estimate in d≥2. It
is a scalar theorem and does not alone establish a refined variance
bound. The previously released d≥4 convex variance stability theorem is
in ../steinerberger-28-convex-stability; its separate claim is unaffected.

Lean 4.33.1 and the pinned Mathlib are specified in lean-toolchain and
lakefile.toml. All source files are under MIT; explanatory text under
CC BY 4.0. AI assistance is disclosed in the repository README.

All three exact source modules passed strict author and independent
source replay using only the standard axioms (propext, Classical.choice,
Quot.sound). The module names are separate from the earlier convex
variance package to avoid duplicate declarations. This is machine
verification and independent AI-assisted review, not human peer review.
