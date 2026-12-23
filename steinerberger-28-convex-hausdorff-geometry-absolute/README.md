# Convex-body Hausdorff stability from relative missing volume

Let K be a nonempty closed convex set having the same Haar volume as a closed ball B(a,r), r>0, in a positive-dimensional real inner-product space of dimension d. Write δ=Vol(B\K)/Vol(B). If δ<10^(-d), then

(hausdorffDist(K,B)/(10r))^d ≤ δ.

This is a genuine geometric estimate in arbitrary center and scale, with no centroid assumption. The precise theorem is `convex_hausdorff_ball_power_le_deficit` in `ConvexHausdorffAbsolute.lean`, SHA-256 4b6594475c3e56f76618b3df1921de03d6de660e0989906b31f852200fab64a4. Its proof first constructs actual inner missing balls by strict separation/Riesz representation and outer protrusion balls by convexity, then a concentric sandwich and a left-limit in the test radius. The arbitrary-scale result uses actual Haar affine preimage volume scaling and a direct Hausdorff sandwich in the original radius. This is a supporting elementary Lean geometric ingredient. Hausdorff-versus-symmetric-difference inequalities for convex bodies under geometric bounds have a prior literature (including work of Groemer and Schneider); no novelty or sharpness claim is made for this isolated estimate or its power/constant. The application to actual distance variance is developed separately.

All four new geometry modules passed strict author and independent neutral Lean 4.33.1 replay, printing only the standard axioms propext, Classical.choice, and Quot.sound. The three normalized geometry sources were freshly independently compiled in module order. The absolute-radius extension was also freshly independently compiled using those exact new dependencies plus the unchanged independently verified earlier base ConvexGeometryCore.lean. Thus the four new modules were independently rebuilt, not the old base module. The actual variance coupling is developed separately.

Mathlib pinned to 0df444a360eaa60ab8c11dca51a86af692955474. Prepare with lake update and lake exe cache get, then run ./replay.sh, which checks exact source hashes and compiles in a fresh temporary directory.
