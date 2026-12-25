<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Exact source and replay index for the global distance-variance classification

Scope: publication/reproduction supplement, not a new fresh-machine all-dimensional kernel replay. The actual native dimension case statements use extended pair-distance variance for all equal positive finite-volume Borel sets, including infinite second moment competitors. The generic completed-Lebesgue endpoint extends this to NullMeasurableSet representatives. Each case has an actual native theorem; generic dispatch/positive-value/equality/scale/completion bridges do not remove the need to verify the actual native cases.

## Fixed source and environment

Use the whole fixed repository tree (all sibling source directories are needed), not an isolated copied package:

```
git clone https://github.com/YOUTH368/steinerberger-28-distance-variance.git
after_clone=steinerberger-28-distance-variance
cd "$after_clone"
git checkout --detach 9cd86accdbe6f7aa25cd308abc60b691aa9ea14f
```

The earlier case endpoint source files were also checked against the fixed public Git blob identities (see PUBLIC-CLASSIFICATION-BLOBS.tsv). The source-only dry-run below used the byte-matched source snapshot, with actual SHA256 closure checks, and does not assert a new network retrieval. Checksums also resolve older README links to predecessor releases in the former wowii-solved-problems repository. For each package the Lean toolchain is `leanprover/lean4:v4.33.1`, the lakefile pins Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. In the current replay environment the Mathlib checkout is exactly that commit, clean, with cached objects. A new reader should install Elan or otherwise provide exact Lean/Lake and run these steps in each named package (use an empty `logs` directory outside it if recording receipts):

```
lake update
lake exe cache get
# next command is package-specific below
```

The first two commands require internet access or equivalent preloaded source and artifact caches. They are documented package preparation, but a completely fresh machine's dependency retrieval/build was not re-tested during this audit. If cache retrieval reports missing objects or Lean identifies an absent dependency module, build the exact missing dependency in the pinned Lake environment (e.g. `lake build <module-name>`), then rerun; do not change the Mathlib pin to make a proof pass. Sufficient disk/RAM/time is necessary: the standalone low-dimensional monoliths and shared BandBase/GeFiveAll are expensive. `-j1 -DElab.async=false -DwarningAsError=true` disables async elaboration and treats warnings as errors; some source computations explicitly set unbounded heartbeat limits, so completing the strict replay (not merely starting it) is important. The native package scripts themselves do not bootstrap Mathlib/Elan. A separate new unified cold replay of the 86-source assembly is in progress; it was not complete at the time of this audit (December 25, 2026).

## Actual endpoint and command map

Paths below relative to the fixed repository checkout. Run the command in the named package directory after the above environment steps. For scripted packages, `sh replay.sh` reconstructs every pinned sibling source in a new temporary directory and checks the combined hashes before any Lean invocation; the temporary objects are removed by trap when the script exits. For d1–4, the README gives a direct single-module Lean command rather than a replay script; `LOW-STANDALONE-SOURCE-SHA256SUMS` is the independent source hash manifest for these historical files (also the d5 base), since those package directories contain no manifest.

| Dimension | package (prefix `steinerberger-28-`) | exact native endpoint (namespace) | command | last-source SHA-256 / generated module(s) |
|---|---|---|---|---|
|1|shell|`DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff` in `Steinerberger28LineExtended.lean`|`lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28LineExtended.lean`|`d6cfd2729d92be640cd1a58e7b15e0fcfc98d672c095176803743938e05eba21`|
|2|planar|`DiskMeanProof.planar_area_evariance_sharp_iff` in `Steinerberger28Planar.lean`|`lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Planar.lean`|`ec5226ac39698994ede0127884c6b2d95f107c7c397dbec16cfeba2ebc2ec976`|
|3|dim3|`VarianceDThree.three_finite_volume_set_sharp_evariance` in `Steinerberger28Dim3.lean`|`lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Dim3.lean`|`c0763bf061e37db4475f1fea6ee9bc2a92ec58d78ea9c92d3b5f7b415ed97d28`|
|4|dim4|`DistanceVarianceSet.explicit_sharp_evariance_four` in `Steinerberger28Dim4.lean`|`lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Dim4.lean`|`e97006c4ceda5d5c5a213f36f13e1a93e0fee99d216cc78a6765a9ed24013c47`|
|5|dim5-exact|`VarianceDFive.sharp_evariance_five_unique_ratio` in `ExactRatio-6.leanpart`|`sh replay.sh`|assembled d5 monolithic source `879de9d001fdab675e997e003c446c9443feeb7c6f0568056ffbe50fc4a7641c`|
|6|dim6|`VarianceDSix.prescribed_volume_dim_six_canonical_shell_evariance`|`sh replay.sh`|`Dim6Borel.lean` `db0dbe0c7a1b9887954699821bbca6e554261a6e7112adc46a2c662796c3de4a`; 29 closure modules|
|7|dim7|`VarianceDSeven.prescribed_volume_dim_seven_canonical_shell_evariance`|`sh replay.sh`|`Dim7Borel.lean` `a359fb3627e3df7deeaabedd541859e6cefa2a562f50a3a60fbe8d56594b91b2`; 10 modules|
|8|dim8|`VarianceDEight.prescribed_volume_dim_eight_canonical_shell_evariance`|`sh replay.sh`|`Dim8Borel.lean` `2fed18b4c074ee900e12b8de5db0c4c5af5a7967fde0f9b1f594b7befd27411f`; 41 modules|
|9|dim9|`VarianceDNine.prescribed_volume_dim_nine_canonical_shell_evariance`|`sh replay.sh`|`Dim9Borel.lean` `ead02167685d3788ebf2380735523774f142b4129d942e092bbd734f95ed21e7`; 15 modules|
|10|dim10|`VarianceDTen.prescribed_volume_dim_ten_canonical_shell_evariance`|`sh replay.sh`|`Dim10Borel.lean` `550284f19f3491cb33c3b033a80235e31a4dcb8ee4791e165f38e5f43193666c`; 44 modules|
|11|dim11|`VarianceDEleven.prescribed_volume_dim_eleven_canonical_shell_evariance`|`sh replay.sh`|`Dim11Borel.lean` `60ba9a6a4093e6d90fa88e53bf00908f52fd6c7b2d384be187db1c907fb87b0f`; 15 modules|
|12,14,...,32 (also 10)|middle-even|`VarianceShellSeries.prescribed_volume_middle_even_canonical_shell_evariance`|`sh replay.sh`|`MiddleEvenGeometric.lean` `85a7f935d9558728b23917643e63a6c406e85fdfc95f629cc5824e1a97592c57`; 32 modules|
|13,15,...,31|middle-odd|`VarianceShellSeries.prescribed_volume_middle_odd_canonical_shell_evariance`|`sh replay.sh`|`MiddleOddGeometric.lean` `2c2ab33e0d94c3a1014b1b0f6637ef9eba3d95a87f01c6d82ad9d4f522115166`; 22 modules|
|≥33|ge33-canonical|`DistanceVarianceSet.prescribed_volume_dim_ge33_canonical_shell_evariance`|`sh replay.sh`|`UniqueDGe33Borel.lean` `2c4c6a46b25fd206c6aeaf6564147c0114d4803ae4853a98172cc2e392eaa042`; 9 modules|
|≥33 exact constant|ge33-explicit|`VarianceHighExplicit.prescribed_volume_high_canonical_shell_evariance_explicit`|`sh replay.sh`|`HighShellExplicit.lean` `8ef00768eb46311cc0bf0813a6b0bc82d76203a03ecc30c03c11662d48d5471a`; 19 modules|

For the d1 shell package the README also asks `lake env lean -j1 -DElab.async=false -DwarningAsError=true Steinerberger28Shell.lean`, which checks the older general shell finite-moment statements. The line endpoint itself imports Mathlib modules only and is standalone; no need to compile that unrelated monolith merely to verify the line theorem. For d≥5 abstract native declarations require actual dimension rank and nontrivial inner product space; d≤11 concrete models are transported by independent equal-finrank linear isometry/physical-Haar lemmas. The `d6–11` and later canonical declarations explicitly give attaining positive-hole shell and every optimizer ⇒ translate; the dual generic lemma fills converse via actual fixedUniform translation and a.e. equality, not by assumption of convexity. The literal sharp equality iff, positive finite value, completed-measurable and arbitrary-v sharp scaling are separate verified generic interfaces; full native all-E branch connections remain to be constructed and checked in a single build. See separate R49/R50 manifests for these bridges, not this historical package index.

## Current source-only dry-check result and trust distinction

`DRY-RUN-STATUS.tsv` and `logs/*.source-only.log` verify all eleven historical scripted package source assembly and SHA manifests, local import-before-importer order, and intended strict Lean flags. Calls recorded in `logs/*.calls.jsonl` came from an explicit **stub** which checks sources and arguments only; it does not invoke Lean, create .olean files or validate proofs. All eleven source-only exits zero, plus six independent low stand-alone source files. Repeated module entries across package dry-runs are deliberate: each package's script independently checks its own closure. This source-only audit is not a fresh complete kernel replay. The earlier actual case package receipts remain the proof verification evidence; R49/R50 source-first actual bridge receipts are separate, and the new unified cold audit is incomplete. Do not identify these source-only checks as proof passes.

Textual scan: ordinary source modules contain no sorry/admit/sorryAx/native_decide/custom axiom declarations or other forbidden markers after stripping comments/strings. There is one exact known `unsafe def` marker, historical `EvenMiddleRaw.lean` SHA `7386e1323a8a480bbc62866b79bb925bc64847cd0c447355f412d9ab5217d256`, imported by both middle-even/odd closures. The declaration `@[tactic radixCert] unsafe def radixCertImpl` computes a finite candidate coefficient list by Lean metaprogram `evalExpr`, provides it as an existential witness, and closes the resulting proof obligation with `decide +kernel`. The untrusted witness-generation tactic does not become an axiom or unsafe theorem: validity follows from kernel checking the produced witness proof; old endpoint `#print axioms` standard-only receipts are still the relevant trust check. It is inaccurate to claim the entire historical source tree has no occurrence of `unsafe`. All new bridging theorem sources in the R49/R50 source-first checks separately passed the stricter no-marker scan.

Mathematical publication acceptance and human peer review remain separate from Lean checks. No absolute priority claim is made. AI assistance was used. This review documentation is CC BY 4.0.


## Related public work

Antoine Lavault, [The Ball Fails to Minimize the Variance of Euclidean Distances in Dimensions Five and Higher](https://hexagonmath.org/2612.04687v1) (version 1, December 20, 2026), proves interval optimality in dimension one, failure of ball optimality in every dimension at least five, local ball results, and a high-dimensional coefficient for fixed bounded radial profiles. His preprint expressly leaves unrestricted global ball optimality in dimensions 2–4 and global positive-hole annulus optimality/necessity of nonconvex minimizers in dimensions at least five open. That distinguishes the global classification here from the overlapping conclusions. Neither an archive timestamp nor a repository revision proves absolute priority.
