# Independent strict replay — round 33: symmetric local variance rigidity
**Status:** PASS of 12 exact new modules, 14 printed theorem-axiom checks. Source-first clean neutral build, no author .olean used. Prior dependencies use previously independently replayed exact-source artifacts; this is a delta replay and not an independent cold rebuild of all of Mathlib.

The neutral runner uses the existing pinned Lean/mathlib environment from r26-full-cold-replay with -j1, -DElab.async=false, -DwarningAsError=true, one module at a time in topological order. Each new immutable source is independently checked against the author manifest/hash and author successful replay status, copied into new/, then freshly compiled with an isolated LEAN_PATH containing new/ and prior/. All fresh .neutral.exit receipts equal 0. All 14 explicit #print axioms endpoints report exactly [propext, Classical.choice, Quot.sound]; no sorryAx in them. Closure manifests bind 163 exact source files (151 verified prior independent artifacts and 12 fresh new), and bind new generated artifacts and replay logs. Scope is limited to these statements; the prior full closure is not newly rebuilt in this delta replay.

## Independent mathematical statement and proof review

- SymmetricProductHalfDefect: positivity and inversion symmetry of actual weighted radial defect on opposite open half spaces imply the positive half costs at most half of the total. No double counting on the zero hyperplane; discarded remainder is nonnegative.
- SymmetricAmbientDiskEnergy: actual ambient weighted defect dominates the scaled disk squared top-graph energy with explicit vanishing geometric error. The vertical segment lies in the positive axial half and within the projected body; the previous geometry provides these facts in the small-H regime.
- SymmetricAsymptoticAnnulus, SymmetricAsymptoticInnerUniform, SymmetricAsymptoticFullUniform: symmetric sharp variance optimality forces the radial moment ratio to its doubled sharp value. Nonnegative energy residuals on the calibrated disk and on the complement of that disk tend separately to zero under the half-defect budget. The quantitative lower-volume argument for a fixed-radius ball and uniform Lipschitz control convert L² convergence to uniform convergence, including the disk boundary. The limit is the calibrated cone on the inner disk and the spherical paraboloid outside, locally uniformly on each fixed bounded transverse disk.
- SymmetricAsymptoticRadialProfile, SymmetricActualRadialTopGraph: the exact norm identity converts scaled axial height to squared radial excess; uniform graph height bounds make the extra quadratic term negligible. The top point is an actual point in the closure, not a freely selected point of a surrogate polynomial.
- SymmetricActualRadialLevelShape: genuine top-graph radial positive superlevels are sandwiched between calibrated transverse disks with a strict level margin. No claim of exact finite-H circularity or a global classification follows from this alone.
- SymmetricAngularLower: every fixed positive level below the apex is attained at projective chord separations from the attaining antipodal pair giving the stated asymptotic lower angular bound. This is the lower half only, not a matching upper angular classification.
- SymmetricNearApexUniqueness: given any chosen exact attaining outward apex pair, every actual near-attaining direction with relative radial-height deficit o(H) is at projective chord distance o(sqrt(H)). The proof chooses the nearer sign, applies the earlier quantitative projective bound, then contrasts a second-apex actual top-profile gap with uniform convergence on a fixed transverse disk. No assumption of fixed moving directions is made.
- SymmetricContinuousDefectTest, SymmetricContinuousDefectAtoms: patch exhaustion allocates one sharp moment coefficient D to each antipodal patch; the nonnegative remainder tends to zero. All support is eventually contained in a fixed compact ball, so a continuous real-valued test need not be globally bounded or globally Lipschitz. If the attaining directions tend to a, patch continuity and remainder control yield the actual normalized weighted-defect functional limit D[f(a)+f(-a)]. The statement concerns weighted-defect integrals, not an arbitrary probability law or unweighted volume convergence.

All asymptotic conclusions here retain the exact unit-admissibility (convex, equal volume, centered), central symmetry, dimension d≥2, positive H→0 and variance-ratio optimality hypotheses in the Lean source. The top graph and angular statements retain the eventual genuine outward attaining apex assumption. The results do not by themselves establish central symmetry of all unconstrained near-minimizers, exact finite-H profiles, full unconstrained shape classification, or new numerical journal acceptance estimates.

## Frozen replay artifacts
- closure-SHA256SUMS SHA256 2d4d34289b07cb8e98e23fcae0382d0703f98e98cd14b8a2aa3f75e36c330280
- receipt-SHA256SUMS SHA256 09c744c6c716a156c7e30a94cf6c990a7a341413f7e39d3455a997296757f412
- source-SHA256SUMS SHA256 be1e02a48f6f3e2c9d82c3c8c007fe35245c6fa94ed15ea9a398869b244a34f0

Exact source hashes:
`406a71fc99ee7baa6835e828623621dda96af08d07a30fc925af791584aac172`  SymmetricProductHalfDefect.lean
`1dfa12dfe6c47dcb31f788e0851c77579266272ae151409a4e8e039d1afa8175`  SymmetricAmbientDiskEnergy.lean
`c152f74b2209098dad9aa4520a6259a06130154bd47e393ed7edc52a68827710`  SymmetricAsymptoticAnnulus.lean
`3f2bd09dd08a0d2ba03e36507e4c74d4c5be9ddab1c47696a4f121764ac893f7`  SymmetricAsymptoticInnerUniform.lean
`5ea85f32cf6f147f2b1136fe56c47f28ca9a0cfb4ee48e53e0c9838a023e034b`  SymmetricAsymptoticFullUniform.lean
`fd8a433200da7e357132500d1d8669d7950b82afdcb9e7707aec4846c7b5511d`  SymmetricAsymptoticRadialProfile.lean
`23f4b903bd0723e9bee948014ffe2e866d57d427844cd0fc045938b06c6fce4a`  SymmetricActualRadialTopGraph.lean
`871f79863e15f2a42029bdc8ceb7fa6449691a7a62f5e6923c251fc37e6f5661`  SymmetricActualRadialLevelShape.lean
`5b7e6c62f618b11a09d1df901f29952e67032e73f479eb25935e23f07c7cd4bc`  SymmetricAngularLower.lean
`c61e3cf76bd2c3950cfac76b9587341f47bf9e63ad5833c7d0dcccf05a92e97b`  SymmetricNearApexUniqueness.lean
`a0ec3ea335c3d189b493d58f864730b1bf131d45a26dfab6c086abfe6b6759dd`  SymmetricContinuousDefectTest.lean
`70188a43d771de5e2c70ee56ec30afab60e658efd39ee5eff90c0cccf6265467`  SymmetricContinuousDefectAtoms.lean
