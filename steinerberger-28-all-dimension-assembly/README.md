<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Canonical optimizer transport and dimension-family interfaces

The main problem in Steinerberger §28 is already covered by separate exact dimension-specific Lean theorems documented in the repository README. The source inventory in this directory records the **earlier public case-wise** classification and the scope of the proofs, at the specified fixed revision. It is an endpoint/byte audit, not a fresh all-case compiler run.

The following new independently source-replayed modules formalize reusable, actual geometric transfer and optimizer-equality obligations for a consolidated statement:

- CanonicalIsometry: actual extended pair-distance variance is preserved by a linear isometry equivalence, including infinite second moment, and canonical positive-hole shell optimization transports isometrically.
- CanonicalModelDispatch: every equal-dimensional finite real inner-product space has a linear isometry equivalence; the exhaustive d≥5 model-dimension dispatch transfers the canonical-shell conclusion *given the case-specific canonical optimizer hypotheses*.
- CanonicalFromSharp: obtains a common positive-hole shell canonical optimization statement from an actual sharp inequality/equality characterization and its stated witness hypotheses.
- CanonicalShellEquality: upgrades canonical shell attainment and optimizer-to-translate classification to an exact optimizer iff translated-shell-a.e. statement, using actual extended variance invariance under translation and equality of uniform laws under null modifications.
- EvenCertificateTransfer: conditional real-polynomial approximation sign and derivative transfer yielding a unique simple crossing. This is a generic ingredient for the alternative full-interval finite-even stationary proof; the arithmetic and actual analytic hypotheses are not discharged here.
- CanonicalBallTransfer and CanonicalBallIsometry: actual closed ball finite benchmark, open/closed sphere-null equivalence, transfer of the sharp equality criterion to canonical ball optimization, and exact isometry transport, under the stated sharp-model hypotheses.
- CanonicalShapeMaster: one actual common shape and optimizer characterization in all dimensions, including a finite benchmark, zero inner radius exactly in dimensions 1–4, positive hole and no convex representative in higher dimensions, and optimizer iff a.e. translated shell. This theorem is conditional on the earlier low/high native case assertions; it is not yet a compiled use of all of those source packages.
- CanonicalShapeValue: from the common shape assertion, there is a finite sharp extended variance value and literal inequality/equality-if-and-only-if for all same-volume Borel competitors. Conditional on that canonical-shape assertion.
- CanonicalDilation: exact positive dilation of actual extended pair variance (including infinity), Haar volume scaling by s^d, uniform-law map identity and fixed-volume value scaling by s².
- CanonicalLineNative and CanonicalLineAnySpace: actually instantiate the earlier strict line interval theorem, using its unchanged source, and transfer to any real finite-dimensional inner-product space of dimension one. This is a completed actual d=1 canonical ball theorem, not conditional on a native branch theorem. The old line source and both new wrappers were rebuilt independently from exact source.

These modules **do not claim** a single fully linked unconditional all-dimensional formal theorem or prove the cases from scratch. The actual case-specific endpoints in the preceding public releases cover the mathematical dimensional classification; the fresh modules simplify the pending combined source assembly and establish general transport and equality infrastructure. Source-level independent replay was strict (exit 0, standard axioms only); see neutral.log and SHA256SUMS.

## Reproduce

Lean 4.33.1; the exact Mathlib revision is in lakefile.toml. Run:

    lake update
    lake exe cache get
    sh replay.sh

Proof prose CC BY 4.0; Lean source MIT. AI assistance was used. No assertion of mathematical peer review or absolute priority.

Compatibility note: CanonicalShellEquality and CanonicalShapeMaster each prove some of the same auxiliary declarations in the same namespace. They are independently replayable modules, but should not be imported together as-is into one Lean environment. The master imports the ball/isometry chain; the equality helper is an alternative proof path. A future fully linked assembly will share these helpers without duplicate declarations.

## R50: completed Lebesgue sets and sharp physical-volume constants

Five additional exact-source modules independently replayed with warnings as errors:

- **CanonicalLineMaster:** unconditional common optimizer classification for every real finite-dimensional inner-product space of rank one, not merely a native-model premise.
- **CanonicalPositiveValue:** actual extended variance is strictly positive for every positive finite-volume uniform law in nontrivial Euclidean space, even without a moment assumption.
- **CanonicalCompletedMeasurable:** a set measurable in the completion of Borel Haar measure has an equal-volume Borel representative with exactly the same uniform law. Consequently the finite positive sharp value, complete equality criterion and nonconvexity conclusion transfer to all Lebesgue-measurable competitors, **conditional on** the Borel canonical-shape assertion.
- **CanonicalDilationSharp:** any attained actual unit-physical-volume minimum transports by dilation to an attained minimum at each positive finite physical volume v, with the exact factor v^(2/d).
- **UnitSharpValue:** defines the literal infimum of actual extended variance over Borel regions and proves it is the attained scaled value, with finite unit-volume coefficient, **conditional on** the unit-volume canonical-shape assertion.

These five new exact source files passed independent delta replay against earlier exact independently verified prerequisites (eight standard-axiom endpoint checks). This is not a new cold build of every original dimension package; the genuinely unconditional all-dimension import assembly is still pending.

Two more independently replayed R50 modules (seven standard-axiom endpoints):

- **UnitSharpIsometry:** exact sharp extended infimum is invariant under linear isometry and identical in any two real finite-dimensional inner-product spaces of equal rank. This statement does not assume existence or classification of an optimizer. The real unit-volume coefficient is therefore dimension-only.
- **UnitSharpCompleted:** the literal extended infimum over completed Lebesgue-measurable sets equals that over Borel sets unconditionally at every volume. With canonical classification at unit physical volume in positive dimension, the coefficient is positive, finite and yields an attained exact sharp value at every positive finite volume.

## R51: single-unit-volume to all-volume completed-measurable main interface

Four independently source-replayed additional modules, nine standard-axiom endpoint checks. The 20 public baseline sources (including the original line theorem) were cold-replayed again before the independent delta runs.

- **CanonicalScaleShape:** transports the entire actual optimizer orbit by positive dilation, including scaled squared radii, sharp value, exact equality iff a.e. translated witness, and exclusion of convex representatives in high dimension. The premise is canonical classification at one volume.
- **CanonicalUnitShape:** transports canonical classification at physical volume one to all positive finite volumes for any positive dimension.
- **CompletedMainFromUnit:** states the paper's actual extended-variance inequality over all completed Lebesgue-measurable equal-volume competitors, the literal sharp infimum and attaining witness, c_d > 0 and the factor v^(2/d), zero inner radius exactly for d≤4, equality iff a.e. translated witness, and no convex representative for d≥5. The sole nontrivial optimization premise is canonical classification at unit volume; it must still be discharged by importing the native dimension-family proofs. It is not yet the unconditional all-dimensional theorem.
- **UnitSharpLine:** unconditional exact infimum for any rank-one real inner-product space of positive finite physical volume: v²/18, including completed Lebesgue-measurable competitors, and unit-volume coefficient 1/18. The actual native interval equality class was verified in the preceding line modules.

The proof's unrestricted global geometry and uniqueness are covered by the separate dimension-specific native packages; this assembly makes the remaining unit-volume case dispatch explicit. It does not claim a human peer review or absolute originality.

- **CompletedMainLine:** unconditional complete main theorem in arbitrary Euclidean dimension one, including actual ball/interval radius v/2, exact normalized physical-volume value v²/18, its attaining Borel witness, literal completed Lebesgue infimum, and equality iff the set agrees a.e. with a translated ball; no additional moment or shape premise. Independent strict source-first replay (two standard-axiom checkpoints).

## R52: actual open connected domain representatives

`CanonicalOpenDomains` independently verifies the original problem's domain scope. The open canonical ball or annulus agrees with the closed squared-radius shell outside a Haar-null set (only spherical boundaries differ). Open annuli of dimension at least two are path connected via the continuous image of a sphere and an interval; zero inner radius is represented by the full open ball. Consequently the same actual extended distance-variance sharp minimum is attained by an open connected domain even when the full competitor class is all completed Lebesgue-measurable sets. This final attainment statement is conditional on the actual canonical Borel classification at that volume. Four new strict independent endpoints use standard axioms; this is a domain-scope lemma, not a new all-dimensional native classification.

`CanonicalDomainInfimum` defines the original literal infimum over open connected regions of prescribed physical volume using the actual extended pair-distance variance. In every positive dimension and positive finite volume, given the actual canonical Borel classification, this infimum is exactly the literal completed-Lebesgue infimum and is attained by an actual open connected region. One additional independently source-replayed standard-axiom endpoint. The premise is discharged by the separate native dimension proofs, not removed in this generic theorem.
