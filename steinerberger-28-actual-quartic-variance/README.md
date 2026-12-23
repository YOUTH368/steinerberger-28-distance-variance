# Actual shell fourth-order variance — author-verified candidate

**Not a release:** both local exact sources have passed strict author
compilation, with independent exact replay still pending. All printed
endpoint axioms were only propext, Classical.choice and Quot.sound.
Do not present the combined candidate as independently verified.

The actual Euclidean shell model uses \(d=n+1\ge3\),
\(t=1/d\), \(u\ge0\), outer radius \(R\), and logarithmic radial moments
\(J_k=\int_u^{u+1}\log^k((u+1)/v)\,dv\). The existing independently
checked actual normalized first-distance moment is in
[steinerberger-28-actual-quartic-mean](../steinerberger-28-actual-quartic-mean);
the independently checked abstract angular–radial model is in
[steinerberger-28-abstract-quartic-model](../steinerberger-28-abstract-quartic-model).

The two local sources are:

- ShellActualSecondFourthTaylorBridge.lean: actual normalized
  squared-distance fourth-order moment through fourth order,
  uniform all nonnegative inner-volume parameters including the
  ball, with residual at most \(32t^5\).
- ShellFourthActualVarianceDirectJoined.lean: direct
  identification of the abstract normalized fourth variance
  theorem with actual geometric shell variance, and subsequent
  radius rescaling on \(\log(u+1)\le U\), \(2tU\le1\).
  Author and independently strict-checked endpoints:
  VarianceRadialError.shell_normalized_actual_variance_fourth_taylor_all
  and VarianceRadialError.shell_unnormalized_actual_variance_fourth_taylor.

The first variance theorem has absolute normalized residual
at most \(44(1{,}891{,}960+132)^2t^5\) for \(u\ge0\). The unnormalized
theorem has explicit compact-parameter remainder at most \(20K^4t^5\)
with \(K=44(1{,}891{,}960+132)^2+48U^4+U+100\). No optimality claim for
the constants or absolute optimal fourth-order coefficient is made.

## Author verification receipts

- ShellActualSecondFourthTaylorBridge.lean: exact source 7bdfb015690179671bdc5b5014b5711581aa93dbfce6d42d81c80964ea7f9055; strict author exit 0, standard axioms; .olean SHA-256 a0228b9e718559717b66d9173b7c76614f911a0b7aef61e0c727523939534b5f.
- ShellFourthActualVarianceDirectJoined.lean: exact source d710c64ebc83a498e6d52bcedfcb1b6bfdecf61824389e540b3fc18351d3d147; strict author exit 0, both endpoints standard; .olean SHA-256 826486bec9e519ced7303b926bf3376ac9a1a0af68c28a1d49de04f1e198f119.

Independent strict replay of ShellFourthActualVarianceDirectJoined.lean
is complete, exit code 0 on the exact source; both actual variance
endpoints depend only on propext, Classical.choice, and Quot.sound,
and the independent compiled artifact is byte-identical to the
author artifact 826486bec9e519ced7303b926bf3376ac9a1a0af68c28a1d49de04f1e198f119.

Scope of this replay: the two actual variance endpoints are independently
verified; their exact source and historical dependencies were audited.
The separately included ShellActualSecondFourthTaylorBridge.lean
has an author strict pass, but has not yet been independently
recompiled. Its sole theorem is not invoked by name in the direct
variance proof; the actual squared-distance identity used for the
variance is proved directly inside the independently checked direct
module. The independent build uses the exact previously checked
dependency closure and the author-built S4 import. We do not claim
a fresh independently rebuilt complete 62-source closure or a
separate independent replay of the S4 helper. The kernel check of the
actual variance endpoint uses standard axioms only.

## Source closure and replay

Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.
The ordered CLOSURE_SHA256SUMS pins all 62 source modules:
57 exact existing sibling prerequisites, three generated canonical
geometry sources, two new local sources. The replay script copies
and checks the full source closure before strict fresh compilation.
Prepare dependencies using lake update and lake exe cache get,
then sh replay.sh; LEAN_BIN, LEAN_DEP_PATH, and PREREQ_ROOT can be
provided for an installed exact environment.

Exposition CC BY 4.0; Lean code MIT; AI-assisted mathematics and
review, not human peer review.
