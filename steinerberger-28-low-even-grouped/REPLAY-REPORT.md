<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Independent grouped replay result

On December 26, 2026, the two grouped source files passed author replay and independent source-first replay on Lean 4.33.1 at the pinned Mathlib revision. The independent reviewer reconstructed the exact original non-import bytes and checked the import union and anonymous section closers. Only the two exact previously separately verified prefix objects were reused; the two grouped objects were compiled anew independently from the exact source bytes.

- ScalarD6Grouped: 35 explicit axiom checks, independently rebuilt object SHA-256 `1ff5f8b3bccb281c223f881df5d95971b3acbd9e04c1c1941bcbb43e512c332f`; includes `VarianceDSix.six_station_root` and `VarianceDSix.optimalRatioSix_bracket`.
- ScalarD8Grouped: 34 explicit axiom checks, independently rebuilt object SHA-256 `7eee75a8e20d5f6c61decfa4f727a8fea67e6130669523d965570851048a28e6`; includes `VarianceDEight.eight_station_root` and `VarianceDEight.optimalRatioEight_bracket`.

All 69 checks use only `propext`, `Classical.choice`, and `Quot.sound` or subsets thereof. The two reviewer logs match the corresponding author logs byte for byte and the four exit receipts record 0. For the two exact prefix modules, the prior strict replay logs contain 11 additional checks. The objects themselves are not included; use the replay script for a source rebuild. This is a grouped scalar-certificate replay, not a fresh global-shape proof and not a substitute for peer review.
