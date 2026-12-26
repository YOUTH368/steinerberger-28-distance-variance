# Even-dimensional station-function refinement: certified partial results

This is a source-only supplement to [the unified distance-variance theorem](../steinerberger-28-unified/). It proves finite exact arithmetic and an actual rank-six root-window extension needed for a stronger global stationary-point theorem. It does **not** assert that the complete all-even stationary-point exclusion on (0,1) or simple-root theorem has been proved by these files.

## Already verified results

- ThinEvenRational and ThinEvenRationalReal: for every even d=6,8,…,32, the specified cutoff c satisfies the exact rational and real endpoint product inequality

  ```
  δ = (1-c)/(1+c)
  (1+δ²) * (1 - ((1-δ²)/(1+δ²))²/(8d))²
    * (1 + δ(1+c^d)/(1-c^d))/(1+1/d) < 1.
  ```

  This includes c=4/5 at d=6, c=17/20 at d=8 and the previous finite cutoffs at d=10–32. The first two factors jointly are nondecreasing in δ on [0,1] for d≥1. These are exact scalar finite arithmetic and monotonicity certificates, not an actual shell expectation/derivative inequality by themselves.

- SixStationExtendedRoot: for the genuine rank-six infinite-series station function H (existing specialized stationF seriesW seriesJ), its unique known root in [0,3/4] remains the unique root in [0,4/5]. The entire added interval [3/4,4/5] has H>0, via an exact rational polynomial certificate and the existing actual analytic series error bound ≤1/100000. No assertion about t>4/5 follows from this module.

- ThinExactRadialFactor: exact first radial power moment formula for a positive mass-one shell window u to u+1 and positive integer dimension; includes monotonicity of δ=(1−t)/(1+t). This is a scalar integral identity, not the full radial factor monotonicity or angular-expectation bound.

- ThinSlopeAlgebra: conditional scalar algebra lemma deduces the strict product comparison M·slope<R²−a² if its displayed angular, mean/slope and radial factor bounds hold. These prerequisites are explicit, not silently discharged for every actual shell.

- ThinRadialMonotone: the radial hyperbolic scalar factor is monotone in the positive hyperbolic parameter for d≥1; the exact substitution yields antitonicity of the radial ratio factor for positive integer d and 0<c≤t<1. This proves the scalar monotonicity ingredient separately.

- ThinEvenScalarBound: combines exact endpoint arithmetic with angular monotonicity to bound the product of the angular and radial scalar factors by 1 strictly on the thin-window range c≤t<1, conditional on the radial comparison at the cutoff. The independently verified radial antitonicity above provides that comparison in its stated range, and ThinEvenUnconditionalScalarBound now discharges it: the displayed angular×radial scalar product is strictly below 1 throughout c≤t<1 in even d=6–32, with no radial comparison premise. This is still a pure scalar inequality, not identification with actual geometric derivatives.

The already established global optimizing-shell classification in the unified repository is not changed or weakened. The stronger uniqueness of all interior stationary points requires additional actual thin-window derivative/exclusion and the relevant station-function bridge; it is not derived here merely from a finite cutoff inequality.

Lean 4.33.1 with pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. All eight new modules passed separate strict author and independent replay, with 20 printed checkpoint declarations total, axiom lists only the standard propext, Classical.choice, Quot.sound. Each exact author and independent object hash and full log/exit matches; no compiled project artifacts included. Detailed independent reviews of the rational and rank-six certificates are retained. The purely algebraic/integral fallback files have no geometry prerequisite imports.

## Replay

This package bundles 8 small exact sources and selects the 3 exact scalar prerequisites (Dim6RadialTerm, Dim6Coeffs, ScalarD6Grouped) from sibling steinerberger-28-unified. Run `bash replay.sh --dry-run` for the exact 11-source hash, topological order and retained 66-checkpoint audit without compiling. For full replay prepare pinned Lean/Mathlib dependencies in the unified sibling (`lake update`, `lake exe cache get`, or build dependencies if unavailable), then `bash replay.sh` here. Optional argument selects the unified folder. It verifies all nine external Git package revisions and tracked cleanliness, exact source hashes, fresh single-worker compilation and all 66 expected axiom-print names/counts/exits, without copying old compiled project objects. This newly packaged full eleven-source cold replay has not itself been executed end-to-end; the source-only dry run was tested and all eight new exact author/independent kernel receipts are included.

Code MIT, proof prose [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). AI assistance was used. Not journal peer review or a priority assertion.
