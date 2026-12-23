# Global convex radius estimate from centered second moment

For every closed convex body K of positive finite Haar volume in a finite-dimensional real inner-product space, let a be its centroid and m the normalized uniform second moment around a. For every x∈K and 0<t<1,

    (1−t)^d t² ‖x−a‖² ≤ m.

This follows from the actual homothetic subbody t*x+(1−t)*K⊆K, its exact normalized Haar pushforward and volume fraction (1−t)^d, and Jensen's inequality for its centroid. For d>0 the choice t=1/(2d), combined with Bernoulli, yields ‖x−a‖²≤8d²m. The dimension dependence is polynomial and no small-deficit hypothesis is imposed. No geometric novelty or optimality claim is made.

Both new exact source files passed strict author and independently fresh neutral replay, with standard axioms only (propext, Classical.choice, Quot.sound). The independent run reused the exact prior verified ConvexGeometryCore cache, rebuilt both new modules, and obtained byte-identical artifacts. This is not a full three-file cold-rebuild claim. Lean 4.33.1, pinned Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. Run lake update and lake exe cache get, then ./replay.sh to verify exact hashes and rebuild in a fresh temporary directory with warnings as errors.
