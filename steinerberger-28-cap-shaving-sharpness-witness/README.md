<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Convex cap-shaving variance sharpness witnesses

For dimension d≥2 and every 0<h≤1/(64·8^{d−1}), the Lean-verified witness is a closed convex body K of the same volume as the centered unit ball B and centroid zero, with

    h/2 ≤ HausdorffDist(K,B) ≤ h,
    (V(K)−V(B))² ≤ 12544·8^{d−1} h^{d+3}.

This upper witness bound proves that no local Hausdorff control with exponent larger than 2/(d+3) can hold uniformly, by the paper deduction from the displayed inequality. It matches the prior independently verified direct variance-Hausdorff lower bound in d=2,3; in other dimensions the native variance wrapper is separate. Neither the prefactor nor the threshold is claimed optimal. The construction uses symmetric cap truncation, positive volume rescale, and the actual annulus variance upper estimate. Constants use an elementary orthogonal Haar product cap upper bound, avoiding explicit dimension-specific sphere volumes.

Exact final witness SHA-256 4e6274882315c5a0fc076fb166705f809e9b336b25f1810405da7b45cfca17f2 strict author exit0, standard axioms only. All eight exact new source modules independently fresh strict PASS, standard axioms only, byte-identical artifacts. Prior exact independently verified geometry caches reused, not an entire 14-file cold rebuild. The final witness itself is independently strict verified, not merely auxiliary lemmas. The separate full real-power impossibility theorem remains optional beyond this witness. Lean4.33.1 pinned Mathlib; run lake update, lake exe cache get, ./replay.sh.
