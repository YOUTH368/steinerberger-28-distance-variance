# Actual spherical angle moment and normalized shell mean, fourth order

This package connects the fourth-order abstract angular–radial
probability model in
[steinerberger-28-abstract-quartic-model](../steinerberger-28-abstract-quartic-model)
to the actual Euclidean shell mean-distance integral used in
Steinerberger's distance-variance problem.

## Actual theorem

For the shell notation in the existing actual third-order package,
let \(d=n+1\ge3\), \(u\ge0\), \(t=1/d\), and
\(R=R_n(u+1)\) be the outer radius. Write
\[
J_k(u)=\int_u^{u+1}\log^k\!\left(\frac{u+1}{v}\right)\,dv .
\]
The actual normalized mean distance of two independent points drawn
from the unit-volume shell, \(M=\mathbb E\|X-Y\|/(\sqrt2 R)\), satisfies
\[
|M-P_4(t,J_1,J_2,J_3,J_4)|\le1{,}891{,}960\,t^5,
\]
uniformly for all \(u\ge0\), including the solid ball \(u=0\).
The exact polynomial \(P_4\) used in Lean is
\[
\begin{aligned}
P_4={}&1-t(J_1+1/8)\\
&+t^2(3J_2/4-J_1^2/4+J_1/8-15/128)\\
&+t^3(-7J_3/24+J_1J_2/8+5J_2/32-7J_1^2/32+
      15J_1/128-75/1024)\\
&+t^4\big(3J_4/64+5J_1J_3/48-7J_2^2/64-17J_3/192+
       7J_1J_2/64+195J_2/512-225J_1^2/512+
       75J_1/1024+75/32768\big).
\end{aligned}
\]

The same module proves the actual tenth even moment of the spherical
angle law,
\[
\mathbb E C^{10}=\frac{945}{d(d+2)(d+4)(d+6)(d+8)},
\]
from the actual sphere-height recurrence, and identifies the actual
shifted angular-volume kernel with the abstract kernel at the
radial logarithmic coordinates. This permits reuse of the
independently formed abstract fourth-order mean proof.

## Lean endpoints

[ShellFourthActualMeanTenthJoined.lean](ShellFourthActualMeanTenthJoined.lean)
contains and prints the axioms of:

- SphereEvenMoment.normalized_ten
- ActualSphereAngle.angleLaw_tenth
- ShellMeanThird.shiftedActualKernel_eq_abstract_fourth_kernel
- ShellMeanThird.shell_normalized_actual_mean_fourth_taylor_all

**Scope limitation.** These are actual spherical-angle and actual
normalized **first-distance-moment** theorems. This package does not
claim a geometric fourth-order variance theorem or an absolute
optimal fourth-order coefficient. It does not claim sharpness of the
explicit error constant.

## Verification and replay

Lean 4.33.1, pinned Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.
The exact source passed strict author compilation and independent
strict source replay, both with warnings as errors. All four printed
endpoint axioms were only propext, Classical.choice and Quot.sound.
The freshly compiled module was byte-identical to the author artefact
(SHA-256 d51ea58ca8c61187bc907ec854c2ae3698f697c3564a4b510b56e9db743a7373).
The independent replay used exact prior checked dependency caches
consistent with the full source manifest. This is not a claim that
all 49 dependency modules were freshly recompiled in one cold build.

SHA256SUMS pins the local source and replay files. The ordered
CLOSURE_SHA256SUMS pins all 49 project source modules imported by
this theorem. The replay script reconstructs the three canonical
generated geometry modules from the same unchanged source fragments
as the earlier actual cubic package, copies 45 exact prerequisites
from the sibling paths in PREREQUISITES, verifies the full closure
manifest, then compiles every source in topological order with
-j1 -DElab.async=false -DwarningAsError=true.

Prepare the pinned Mathlib dependencies with lake update and
lake exe cache get, then run sh replay.sh.
Alternatively set LEAN_BIN and LEAN_DEP_PATH to the exact installed
toolchain and pinned dependency path; PREREQ_ROOT defaults to the
repository parent.

Exposition CC BY 4.0; Lean code MIT; AI-assisted mathematics and
independent AI-assisted Lean verification, not human peer review.
