# Steinerberger §28: angular contribution to distance variance

This package concerns one ingredient of the high-dimensional expansion, not
the variance of a whole shell or the asymptotics of the minimizing shell.

Let \(C\) be the dot product of two independent uniform directions in
dimension \(d\ge3\). The package constructs that law, proves its reflection
symmetry and support in \([-1,1]\), and verifies the second, fourth and sixth
moments \(1/d\), \(3/[d(d+2)]\), and \(15/[d(d+2)(d+4)]\).
For \(|B|\le1\), put \(m=\mathbb E\sqrt{1-BC}\). Then

\[
 \left|1-m^2-\frac{B^2}{4d}-\frac{7B^4}{32d^2}\right|\le\frac{8}{d^3}.
\]

The final Lean endpoint is
`ActualSphereAngle.angular_factor_variance_approximation` in
`JoinActual.lean`. Conditioning on two radii motivates the coefficient \(B\);
this theorem does not integrate over the radii or identify the next coefficient
of the optimal shell value.

## Replay

From this directory in the full repository checkout, use Lean 4.33.1:

```sh
lake update
lake exe cache get
./replay.sh
```

The checker verifies the pinned source hashes and compiles the complete
project-level dependency closure from sources in a fresh temporary directory.
It may reuse the pinned Mathlib cache and treats Lean warnings as errors.
The geometric dependency sources are kept in their existing adjacent packages.

Lean source is MIT. AI assistance was used in the mathematics and formalization.

## Verification scope

The final theorem and its geometric prerequisites passed independent
warnings-as-errors replay from the complete source bodies, without compiled
project-level dependencies. The checked endpoint uses only `propext`,
`Classical.choice`, and `Quot.sound`. This is a formal replay and scope
review, not journal peer review.
