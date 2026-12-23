# Actual S4/V4 and optimizing absolute quartic limit — strict author and independent verification

**Strict author and independent exact-source verification.** Corrected joined source
006c6c8a5132c854275ef60b811e57338f7110b84469a0b4a775c0caabb9c095
passed Lean 4.33.1 strict exit 0 on 2026-12-23 17:21 Beijing time.
All six printed endpoints depend only on propext, Classical.choice,
Quot.sound. Named compiled artifact SHA-256
1bb777e4bba59cad5d18bd9679cfe8726a44fdb1667d6176638e775bc7e26e42.
An independent strict exact-source replay also exited 0 at 17:28 Beijing time on 2026-12-23, printed the same six standard-axiom endpoints, and produced the byte-identical named compiled artifact. The 85 source hashes and topological import order were checked; previously independently verified immutable dependency artifacts were reused. This is not a claim of a fresh cold build of all 85 sources. This joined exact source omits the
previous author-only S4 split import, proves the actual second-moment
identity and fourth-order expansion via the dual abstract exponential
moment, and then the direct normalized/unnormalized variance expansion.
It also composes the fixed-shell absolute fourth limit with the prior
independently verified optimizing gain.

The new joined source passed strict author and independent replay; the separate actual
root scalar coefficient identity is already author and independently
strict verified. Prior direct actual V4 endpoints independently passed
in a source with an author-only S4 import; this joined source does not
import that S4 module. The six endpoints are:
- shell_actual_normalized_second_eq_log_window
- shell_normalized_actual_second_fourth_taylor_all_via_abstract
- shell_normalized_actual_variance_fourth_taylor_all
- shell_unnormalized_actual_variance_fourth_taylor
- fixed_shell_fourth_coefficient_limit
- shell_minimizer_absolute_fourth_limit

All six author and independently checked; the last concerns an eventual sequence of
actual normalized shell minimizers. Existing Borel shell attainment
and scaling identify the global optimum, but the new direct global
infimum/volume wrapper is a separate target.

## Statement scope

Write d=n+1, t=1/d, u≥0, and J_k for the kth logarithmic
radial moment. The actual normalized squared-distance moment has a
fourth-order Taylor remainder ≤32 t⁵ for every n∈ℕ and u≥0.
The actual normalized pair-distance variance fourth-order expansion
holds for n≥2, u≥0, including the ball; the actual unnormalized
variance expansion has explicit fifth-order remainder on
log(u+1)≤U, 2tU≤1. Constants are explicit but not sharp.

For any eventual actual shell-minimizing sequence, let r>0 solve
r coth(r)=3/2, u*=volumeParameter r, H=log(2 sinh r),
A=(9−4r²)(4r²−3)/(8r²), and
B=(3/2−r)(r²+3r/2−43/8−129/(16r)).
The fixed-reference fourth coefficient is

    C4 = −(2/3)H³+(2r²−5/8)H²+(15r²/2−455/32)H
         +11r⁴/24+289r²/32−16363/1024.

The optimized absolute fourth coefficient is C4−B²/(2A).
In the actual minimizing-sequence theorem this is the limit of d⁴
times the variance after subtracting its first three terms evaluated
at the limiting parameter u*. The theorem is a limit statement
(o(t⁴) after adding the optimized fourth term), not an explicit
fifth-order remainder for the optimizers. The independent scalar
interval theorem encloses this expression in (−1.43,−1.34).
The separate attained global infimum and arbitrary-volume wrappers
are not part of this joined source.

Exact ordered closure, prerequisite paths, canonical geometry source
reconstruction, pinned Lean4.33.1 and Mathlib in manifests.
