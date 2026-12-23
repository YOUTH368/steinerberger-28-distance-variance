<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Convex cap-shaving variance sharpness witnesses

For dimension d≥2 and every 0<h≤1/(64·8^{d−1}), the Lean-verified witness is a closed convex body K of the same volume as the centered unit ball B and centroid zero, with

    h/2 ≤ HausdorffDist(K,B) ≤ h,
    (V(K)−V(B))² ≤ 12544·8^{d−1} h^{d+3}.

This upper witness bound proves that no local Hausdorff control with exponent larger than 2/(d+3) can hold uniformly, by the paper deduction from the displayed inequality. It matches the prior independently verified direct variance-Hausdorff lower bound in d=2,3; in other dimensions the native variance wrapper is separate. Neither the prefactor nor the threshold is claimed optimal. The construction uses symmetric cap truncation, positive volume rescale, and the actual annulus variance upper estimate. Constants use an elementary orthogonal Haar product cap upper bound, avoiding explicit dimension-specific sphere volumes.

Exact final witness SHA-256 4e6274882315c5a0fc076fb166705f809e9b336b25f1810405da7b45cfca17f2 strict author exit0, standard axioms only. All eight exact new source modules independently fresh strict PASS, standard axioms only, byte-identical artifacts. Prior exact independently verified geometry caches reused, not an entire 14-file cold rebuild. The final witness itself is independently strict verified, not merely auxiliary lemmas. The separate full real-power impossibility theorem remains optional beyond this witness. Lean4.33.1 pinned Mathlib; run lake update, lake exe cache get, ./replay.sh.

## Direct optimal-power impossibility theorem

For every real 0<p<d+3 and c,η>0, there exists a closed convex same-volume
zero-centroid K with 0<H<η, G²<η, and G²<c H^p, where H is the actual
Hausdorff distance and G is the actual pair-distance variance gap.
This is a direct formal quantification of the inability to improve the
local Hausdorff exponent beyond 2/(d+3), independently of any optimal
numerical coefficient. The theorem uses the exact previous witness.
Exact new source SHA-256 98e6b3ecfb791060bc870242adce95e3cc334ad01df054ba1582a7d845947c82;
author and separate strict independent Lean replay both EXIT0, only
standard axioms, named compiled artifact SHA-256
d3e12cc68dd2b65567cc053c5723d4fbaddc210b46438eee3bdd31fad8cd3aad
identical. Previous 14-source closure independently verified.
