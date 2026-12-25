# §28 exact classification audit (R49)

Public repository YOUTH368/steinerberger-28-distance-variance, fixed commit 9cd86accdbe6f7aa25cd308abc60b691aa9ea14f (read via GitHub API, main at 21:08 Beijing), URL https://github.com/YOUTH368/steinerberger-28-distance-variance/tree/9cd86accdbe6f7aa25cd308abc60b691aa9ea14f . Exact Git blob SHA comparison against local public snapshot 337a631eed8ae7dc489991fb17bd0ebe7d9f9b0c matches every listed file (24 source/assembly parts; TSV). This audit reads exact endpoint signatures and replay scope; it is not a new full Lean replay of every dimension.

## Exact endpoints, all positive finite volume, Borel sets, extended variance

Paths below relative to fixed commit; each package has its README, pinned Lean 4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and exact replay instructions/hashes. S =ᵐ[volume] ... is equality outside a Lebesgue-null set, not pointwise uniqueness. Finite covariate moment is **not** a premise of the final set-level endpoints.

| dimension | exact public source and declaration | literal scope |
| --- | --- | --- |
| 1 | steinerberger-28-shell/Steinerberger28LineExtended.lean:828; DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff | v real >0, MeasurableSet S and volume S=ofReal v; evariance ≥ ofReal(v²/18), equality iff S=a.e. Ioc b(b+v). Concrete ℝ. |
| 2 | steinerberger-28-planar/Steinerberger28Planar.lean:5545; DiskMeanProof.planar_area_evariance_sharp_iff | MeasurableSet S in ℂ, nonzero finite volume; bound c₂v; iff a.e. closedBall a √(v/π). |
| 3 | steinerberger-28-dim3/Steinerberger28Dim3.lean:4667; VarianceDThree.three_finite_volume_set_sharp_evariance | MeasurableSet S in concrete WithLp 2 (ℂ×ℝ), nonzero finite volume; bound c₃v^(2/3), iff a.e. ball a r. |
| 4 | steinerberger-28-dim4/Steinerberger28Dim4.lean:8429; DistanceVarianceSet.explicit_sharp_evariance_four | v ENNReal ≠0,∞; measurable S, volume v; bound ofReal(c₄ √v.toReal), iff a.e. open equal-volume translated ball. Concrete four-space. |
| 5 | steinerberger-28-dim5-exact/ExactRatio-6.leanpart:172; VarianceDFive.sharp_evariance_five_unique_ratio | exact sharp value c₅v^(2/5), literal iff a.e. translate of ratioShell v optimalRatioFive; bracket 0.229319777<t<0.229319778; positive hole; all assembly parts checked plus base steinerberger-28-dim5/Steinerberger28Dim5.lean. |
| 6–11 | steinerberger-28-dim6/Dim6Borel.lean:289; dim7/Dim7Borel.lean:317; dim8,9,10,11/Dim*Borel.lean:248; namespace VarianceD{Six,Seven,Eight,Nine,Ten,Eleven}; declarations prescribed_volume_dim_{six,seven,eight,nine,ten,eleven}_canonical_shell_evariance | Concrete Euclidean product models of indicated dimension; ∃ a,b with 0<a<b, exact ratio and sharp c_d v^(2/d), SetCompetitor v shell a b, lower bound against every measurable S volume v, every minimizer a.e. translate of same shell and no convex representative. Written optimizer implication, not literal iff binder. |
| 12,14,…,32 (also 10) | steinerberger-28-middle-even/MiddleEvenGeometric.lean:200; VarianceShellSeries.prescribed_volume_middle_even_canonical_shell_evariance | Generic finite-dimensional real inner product E [MeasurableSpace] [BorelSpace] [Nontrivial], 10≤d≤32, Even d, finrank=d, positive finite v. Exact stationary t in certified strict rational interval, actual series value and canonical optimizer classification, no convex representative. |
| 13,15,…,31 | steinerberger-28-middle-odd/MiddleOddGeometric.lean:535; VarianceShellSeries.prescribed_volume_middle_odd_canonical_shell_evariance | Generic E, 6≤k≤15, d=2k+1. Exact polynomial stationary root, bracket length 1e-8, actual value and canonical optimizer classification, no convex representative. |
| ≥33 | steinerberger-28-ge33-canonical/UniqueDGe33Borel.lean:183; DistanceVarianceSet.prescribed_volume_dim_ge33_canonical_shell_evariance | Generic E, d≥33; positive-hole canonical shell attainment + every optimizer a.e. translate, no convex representative. This theorem alone does not compute c_d. |
| ≥33 exact value | steinerberger-28-ge33-explicit/HighShellExplicit.lean:148; VarianceHighExplicit.prescribed_volume_high_canonical_shell_evariance_explicit | Generic E, d≥33, finrank=d; ∃ unique stationary ratio t∈(0,1), exact convergent series value c_dv^(2/d), positive-hole attaining shell; same classification and no convex representative. Not an elementary solution or numerical ratio interval. |

Dimension coverage is exhaustive by cases (d1–11 concrete Euclidean models; generic even 10–32 and odd 13–31; generic ≥33). A mathematical theorem on ordinary Euclidean ℝ^d follows by isometric coordinate identification. A literal single all-E Lean theorem does not yet follow syntactically from these modules; need dimension transfer/transport for low concrete cases and a dispatch wrapper. Adjacent shells use different open/closed endpoint conventions, irrelevant a.e. with round spheres null.

## Exact common Borel/finite/infinite/translation scope

In steinerberger-28-positive-hole/SetPrerequisites.leanpart:
- uniformOn v S = (v⁻¹ • volume).restrict S, probability proved at actual volume v>0 finite.
- pairEvariance μ = ProbabilityTheory.evariance (fun p => ‖p.1-p.2‖) (μ.prod μ).
- pairEvariance_eq: if pair squared-distance integrable, equals ENNReal.ofReal(pairVariance μ), otherwise ∞; real pairVariance defined via actual second moment minus square of actual first moment. No totalized real indefinite integral used as objective for infinite moment competitors.
- SetCompetitor v S includes finite pair squared moment but used only for the **attaining bounded shell** or to pass back to finite theory after proving any optimizer is finite. Final lower and optimizer hypotheses quantify all measurable equal-volume S,T.
- shell a b is {x | a≤‖x‖² ∧ ‖x‖²≤b}; so a>0 means strictly positive inner radius √a, and a<b positive thickness. Translation preimage (fun x=>x-z) ⁻¹' shell a b is exactly center z, a.e.
- variance_map_add transports finite pair variance by translation; common uniform map and restriction equality lemmas implement translation/a.e. equality. The lower d1–5 literal iff also establishes converse on a.e. shape. Later d6+ the endpoint supplies canonical attainment and one-way classification; translation and a.e. law invariance gives converse mathematically, but don't present as literal biconditional unless a separate wrapper verified.

The generic all-d≥5 positive-hole endpoint is DistanceVarianceSet.prescribed_volume_dim_ge_five_positive_hole_evariance_minimizer_and_all_optima in steinerberger-28-positive-hole/PositiveHoleEvariance.leanpart:108; it proves attainment, any optimizer has some positive-hole shell, and no convex representative, but does **not** itself identify one common shell. The exact dimension-by-dimension endpoints above are needed for common-shape uniqueness. d5 no-convex follows from this generic endpoint or direct geometry.

## Explicit constants low d

c₁=1/18; c₂=[1-(128/(45π))²]/π; c₃=(174/1225)(3/(4π))^(2/3); c₄=(√2/π)[4/3-(16384/(4725π))²]. d5 explicit polynomial ratio objective and unique root; d6–11 exact dimension-specific c_d; mid even actual convergent series, mid odd polynomial; ≥33 actual convergent series at unique stationary t. No absolute prior-publication priority asserted. The source audit supports all-dimensional shape classification as a case-split result, not a literal single formal statement before the planned all-dimensional wrapper.
