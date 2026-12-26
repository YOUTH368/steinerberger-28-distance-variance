<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Actual high-dimensional canonical optimizer bridge, d ≥ 33

The existing nine-source native package independently proves the actual fixed-positive-finite-volume optimizer classification in arbitrary real finite-dimensional inner-product spaces of dimension at least 33, for the extended pair-distance variance with no moment hypothesis on arbitrary Borel competitors. The centered canonical minimizing spherical shell has strictly positive inner radius; all optimizing sets equal translates of that shell a.e., and no optimizer has a convex representative.

`CanonicalGe33Native.lean` directly imports the exact existing native Borel theorem and common `CanonicalIsometry` definition and states the shared actual `canonicalShellAt_dim_ge33` theorem without a native-case assumption. The nontrivial ambient instance is inferred from dimension. It is one actual branch of the unified assembly, not a new independent proof of the analytic estimates or a single all-dimensional theorem. The prior high explicit series package separately gives the unique stationary ratio and exact scalar sharp-value characterization.

Exact pinned reproduction: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Run lake update, lake exe cache get, then sh replay.sh in this folder. The 11-source closure reconstructs the exact nine native historical source files, common isometric interface, and new adapter; CLOSURE_SHA256SUMS pins every source. Reproduce in fresh temporary directory with warnings as errors.

The native source recompile and new adapter's independent replay status are in the verification log. No claim of absolute priority or human peer review. AI assistance used. Lean sources MIT; documentation CC BY 4.0.
