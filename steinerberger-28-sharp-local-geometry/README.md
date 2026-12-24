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
