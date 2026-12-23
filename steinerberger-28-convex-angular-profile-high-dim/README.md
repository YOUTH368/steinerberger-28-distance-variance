# Angular convex variance stability in dimensions at least four

## Actual theorem

Let E be a finite-dimensional real inner-product space of dimension d≥4. For every convex K of positive finite Haar volume, let a be its centroid and B=closedBall(a,r) the same-volume ball centered at a. Write δ=Vol(B\K)/Vol(B), V(A)=Var(‖X−Y‖) for independent normalized-Haar-uniform X,Y in A, and k=1+2/d.

Then δ<1 and
```
V(K) - V(B) >= V(B) * Psi(k,delta)
Psi(k,delta) = max(2*k*(k-1)*delta^2,
                  if 1 <= k*delta then (1-delta)^(1-k)-1 else 0).
```

Thus the quadratic coefficient is 4(d+2)/d², twice that of the previously published convex quadratic bound. In the upper range δ≥d/(d+2), there is also the tail lower bound V(B)((1−δ)^(-2/d)−1). These are two lower bounds, not a sharpness or equality classification for the true variance or convex shape. For d≥5 the theorem concerns convex competitors only and is consistent with nonconvex shell minimizers of the unrestricted problem. No measurability, boundedness, closure, analytic-comparison or radius assumptions remain in the final statement beyond the indicated convexity and volume hypotheses. The centroid and volume radius are actual, not freely chosen.

The exact endpoint is `ConvexDistancePolar.actual_finrank_ge_four_variance_angular_profile` in `ConvexAngularVarianceFullProfileHighActual.lean`, SHA-256 `c5a8cd0a6eecc087dd349ed0057708432dd50b5519d0a99147a930abcc682062`. The same file proves `actual_finrank_ge_four_unitBall_comparison`. Both compile under Lean 4.33.1 strict author and separate independent neutral replay, each with exit code 0, and print exactly the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The independent replay used the 19 exact previously verified dependency modules: the new angular scalar and geometry components had been independently checked in the preceding round, and the unchanged earlier high-dimensional comparison modules were reused from previously independently verified caches. All dependency source hashes were matched to the manifest, including BandBase reconstructed from the published five parts. The high wrapper itself was freshly independently compiled; this audit is not a claim of a new all-20-file cold rebuild.

## Argument and component map

- `StarBodyRpowTwoBin`, `StarBodyRpowPinskerStrong`, `StarBodyRpowDeficitStrong`, `StarBodyRpowTailProfile`, `StarBodyRpowAngularProfile`: bounded angular-coordinate two-bin Jensen, complementary-exponent curvature and upper-range envelope. For k∈[1,2], a probability-space coordinate g∈[0,1] of mean v>0 has δ=(v−E min(g,v))/v<1 and E g^k≥v^k(1+Psi(k,δ)).
- `StarBodyCutoffMomentsAllDim`: exact normalized Haar direction-radius mixture, cutoff volume and squared-distance integral.
- `StarBodyNormalizedAngularProfileAllDim`: actual same-volume normalized star-body second moment deficit.
- `ConvexAngularVarianceFullProfile`: affine transport and a.e. closure for arbitrary convex K, parameterized only by the unit-ball variance comparison criterion.
- `ActualStrongRadiusComparison`, `BandBase` and previously checked auxiliary modules: actual high-dimensional same-moment variance comparison.
- `ConvexAngularVarianceFullProfileHighActual`: removes the criterion via that actual high-dimensional comparison.

The bound is an application of a two-bin power-divergence inequality, not a claim that the isolated scalar inequality is novel. The upper-range envelope is exact in the unconstrained two-bin distribution problem, not necessarily for convex bodies or actual pair-distance variance.

## Reproduction

Lean toolchain: `leanprover/lean4:v4.33.1`. Mathlib revision: `0df444a360eaa60ab8c11dca51a86af692955474`.

In this directory, use `lake update` and `lake exe cache get` to prepare the pinned dependencies. Run `./replay.sh`. It checks the exact full 20-file source manifest, copies sources to a fresh temporary directory and compiles modules in dependency order using `-j1 -DElab.async=false -DwarningAsError=true`. Optional `LEAN_BIN` and `LEAN_DEP_PATH` provide a ready pinned Lean/Mathlib environment. Fresh machines may need additional dependency compilation (`lake build`) if cached modules are missing.

Sources are standalone with the pinned Mathlib dependency; the prior BandBase source is exactly reconstructed from the same previously published source parts. No `.olean` files are included.

For the power-divergence Pinsker inequality underlying the scalar
quadratic estimate, see G. L. Gilardoni, *On Pinsker's and Vajda's
Type Inequalities for Csiszár's f-Divergences*, IEEE Transactions
on Information Theory 56 (2010), 5377–5386,
https://doi.org/10.1109/TIT.2010.2068710. We claim the geometric
variance application, not priority for that scalar inequality.
Proof exposition CC BY 4.0; Lean code MIT. The independent
replay is AI-assisted verification, not human peer review.
