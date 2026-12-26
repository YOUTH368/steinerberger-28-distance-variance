# Grouped low odd + all odd exact source provenance

The group lifts the imports of two earlier author draft files, uses the already strictly checked CanonicalMidOddNative and OddLowCertificates as imports, and concatenates their bodies. Byte comparisons of each body (excluding only import lines and duplicate SPDX comments) passed. This establishes source provenance, not proof correctness; strict replay is separate.

- CanonicalLowOddNative.lean original SHA256 365f45789854fafeb28e8aade5bc7a5d6dfcd303eda531fbedd5fd06cf7099e5, exact retained-body SHA256 02bdba65487b7bd3054709520b4d9898d92957440c8120d2fe9ab089bd8e8a14.
- CanonicalOddAllNative.lean original SHA256 f6cd961d201c9fdf4f4b60fb49b336c71134a10c2bba4f98d7d76b1c2d61f7c0, exact retained-body SHA256 38f03086453e9841797110becad76cece0623021584565816e941a095a466dc5.
- CanonicalLowOddAndAllGroupedDraft.lean SHA256 edfdc9f74355159cec43bb61d4be88db17cceb45b6c1249b4fe4ff84db080b10.

