<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Grouped exact scalar certificates in dimensions six and eight

This is an alternative modular replay of the scalar stationarity certificates in the original [dimension-six](../steinerberger-28-dim6/) and [dimension-eight](../steinerberger-28-dim8/) packages. It is a compilation/dependency simplification, not a new extremal-shape theorem. It preserves the mathematical statements and proof bodies of the original sources. The grouped files yield the exact scalar stationary root and verified ratio bracket in each dimension; the separate geometric packages contain the actual global classification of arbitrary Borel competitors.

The original public source reference is commit `e7f4b6396ce796e7f7673c0669a04ebbbd401d8b`. The non-import bodies of the fourteen grouped source files are unchanged, with section delimiters and import union needed to isolate their module-level context. Two exact prefix files remain separate. `GROUPED-PROVENANCE.json` records original source and body SHA-256 hashes and imports; `ORIGINAL-SHA256SUMS` and `AUDIT.log` document the independent source comparison. The original grouped declarations must not also be loaded from the old individual modules in the same import closure.

## Reproducibility

With Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, run:

```sh
lake update
lake exe cache get
sh replay.sh
```

The script checks exact source/receipt hashes, then builds the four modules in a fresh directory with warnings treated as errors and synchronous elaboration. The author and independent replay logs record the actual `#print axioms` endpoints. The group results are scoped to the scalar certificates; no new all-dimensions theorem is claimed.

Lean code: MIT. Proof prose: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). AI assistance was used.
