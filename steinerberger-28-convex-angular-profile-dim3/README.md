# Strong actual 3D angular convex variance profile

Let K be any convex set of positive finite Haar volume in a real inner-product space of dimension three, B its equal-volume closed ball centered at its actual centroid, δ=Vol(B\K)/VolB, and V the actual independent uniform pair-distance variance. Then δ<1 and

V(K)−V(B) ≥ V(B) max{20δ²/9, (1−δ)^(-2/3)−1 when δ≥3/5, 0 otherwise}.

The Lean theorem is actual_finrank_three_variance_angular_profile. It has no extra measurability, closure, comparator or analyticity hypotheses. The generic geometry theorem in ConvexAngularVarianceFullProfile remains conditional on UnitBallMomentVarianceComparison for dimensions other than the native 3D wrapper. The angular profile arises from actual Haar volume/moment laws and pointwise two-bin curvature with a positive-mean normalized coordinate. It is a lower bound, not an exact convex optimal profile or claim of sharpness of variance. Previous d3 raw-shell theorem remains valid but is not required to be stronger.

All nine new exact sources strictly author-checked Lean4.33.1, all printed axioms standard only (propext, Classical.choice, Quot.sound). Five scalar components and all four new geometry source modules independently strictly replayed. The independent geometry builds used the exact previously checked base and fresh new source chain; all printed checkpoints standard, not a claim of one complete historical cold replay. Existing base files copied unchanged from prior d3 profile package. Exact source checks required before replay. No external submission.

Standalone replay uses Lean 4.33.1 and Mathlib pinned at
0df444a360eaa60ab8c11dca51a86af692955474. Prepare the pinned
dependencies using lake update and lake exe cache get, then
run sh replay.sh (or set exact LEAN_DEP_PATH and LEAN_BIN).
The script checks all source bytes and creates a fresh temporary
directory for the ordered 26-source build.
Exposition CC BY 4.0; Lean code MIT; AI assistance and separate
AI-assisted verification are not human peer review.
