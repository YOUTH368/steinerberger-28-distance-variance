# Actual convex Hausdorff stability, sharper cylinder exponent

Let K be a closed nonempty convex set of the same Haar volume as any closed ball B(a,r), r>0, in a positive-dimensional real inner-product space of dimension d. Let δ=Vol(B\K)/Vol(B) and H=hausdorffDist(K,B). Then

    δ² < (1/64)^(d+1)  ⇒  (H/(32r))^(d+1) ≤ δ².

Equivalently small δ implies H≤32r δ^{2/(d+1)}. This is an actual geometric-distance estimate with arbitrary center/scale, no centroid assumption and no extra analyticity. Hausdorff-versus-symmetric-difference stability for convex bodies has a prior literature (including work by Groemer and Schneider). No novelty or sharpness claim is made for this isolated geometric estimate, its power or its constant. The role here is an exact supporting Lean ingredient for actual pair-distance variance.

The proof first gives a genuine Haar product-cylinder lower bound: a set containing a unit-axis cylinder of axial interval [a,b] and orthogonal transverse radius ρ has relative mass at least (b−a)ρ^{d−1}/2. The unit ball is contained in the orthogonal product of its line and orthogonal unit balls. Exact inner cap and outer cone cylinders give a two-sided concentric sandwich under the squared-deficit threshold. A left limit yields the nonstrict power inequality; actual affine Haar preimage scaling then transports the result to arbitrary radius and center.

The exact endpoint `convex_hausdorff_cylinder_ball_power_le_deficit` is in `ConvexHausdorffCylinderAbsolute.lean`, SHA-256 e634e88e8d0a95554c0f123470c3d8578f0906d6afa13f95649793e292ed49f9.

All four new sources passed strict author and fresh independent neutral Lean compilation, printing only standard axioms propext, Classical.choice, and Quot.sound. The complete seven-module normalized closure is exact independently verified. The new absolute-radius extension was freshly independently compiled with those neutral modules and the prior independently verified arbitrary-center geometry and ConvexGeometryCore exact sources. All ten closure source checks passed; older base modules were reused from independent caches, not new author imports. This is not a claim of a new cold all-ten-file rebuild.

Lean4.33.1, pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Run lake update and lake exe cache get, then ./replay.sh (exact full closure and fresh temporary strict build). The closure consists of ten exact named sources, no oleans.
