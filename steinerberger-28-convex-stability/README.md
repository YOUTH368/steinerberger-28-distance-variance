# Quantitative stability of the centroid ball (Steinerberger §28)

This source closure checks the Lean theorem
`ConvexDistancePolar.actual_convex_centroid_ball_variance_quadratic_deficit`.
Let \(E\) be a finite-dimensional real inner-product space, \(d=\dim E\ge4\), and let \(K\subseteq E\) be convex with positive finite ambient Haar volume. Put \(a=\mathbb{E}_{X\sim U_K}[X]\), and let \(B=\overline B(a,r)\) be the centroid ball with the same volume. With \(V(S)=\operatorname{Var}(\|X-Y\|)\) for independent uniform points in \(S\), and \(\delta=\operatorname{Vol}(B\setminus K)/\operatorname{Vol}(B)\), the theorem gives \(r>0\), exact volume equality, and
\[
V(K)-V(B)\ \ge\ \frac{2(d+2)}{d^2}\,V(B)\,\delta^2.
\]
Because the volumes agree, \(\delta=\operatorname{Vol}(B\triangle K)/(2\operatorname{Vol}(B))\). The code formulates \(\delta\) by the one-sided missing volume. No separate measurable-set assumption or analytic comparator is a hypothesis of the top theorem. The comparison is within convex sets; it is not a claim that balls minimize over arbitrary measurable competitors in these dimensions. No sharpness claim is made for the displayed coefficient, and no result for \(d=2,3\) is asserted by this Lean closure.

## Replay

The exact top source SHA-256 is `c17b55898d90fe3b10351c97164e9e49d3541ad24a2dd9c6e3b04597e6d6a0bd`. The exact author and independent replays used Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`; each checked all 22 printed checkpoints with only `propext`, `Classical.choice`, and `Quot.sound`. The script reconstructs the exact published BandBase from its five source parts and copies the four existing radial comparison sources from the neighboring directories. It verifies the complete eight-file source closure, then builds each named module in a fresh temporary directory. Run it within this repository checkout; no external project sources beyond pinned Lean/Mathlib are required. Do not concatenate the modules, because their module names are imported explicitly.

With `elan`, `lake`, and GNU `sha256sum` installed, from this directory run:

```sh
lake update
lake exe cache get
sh replay.sh
```

If the dependencies are already built in the pinned environment, optional `LEAN_BIN` and `LEAN_DEP_PATH` override Lake's executable and dependency path. Local source/document verification is in `SHA256SUMS`, and the complete named closure and order are in `CLOSURE_SHA256SUMS` and `replay.sh`.

## Source layout

* `BandBase.lean`: reconstructed from the five exact existing positive-hole parts (no duplicate source in this folder).
* `InverseMomentCap.lean`, `MixtureJensenScalar.lean`, `RadialLawFubini.lean`, and `RadialPotentialComparison.lean`: existing radial comparison dependencies, copied unmodified from `../steinerberger-28-convex-optimality` during replay.
* `ConvexGeometryCore.lean`: pure geometric star and affine transport extracted from the previous exact convex proof.
* `ActualStrongRadiusComparison.lean`: exact same-second-moment comparison connecting the radial proof to actual IID distance variance.
* `ConvexVarianceStability.lean`: exact top file, including Haar two-shell exchange, actual normalized moments and the unconditional convex stability statement.

Lean source licensing follows the accompanying MIT license. The explanatory mathematical text in this README is available under CC BY 4.0.

The actual final source was also compiled under the intended name `ConvexVarianceStability`. Machine verification and independent AI-assisted review are not human peer review. This project discloses AI assistance in its root README.
