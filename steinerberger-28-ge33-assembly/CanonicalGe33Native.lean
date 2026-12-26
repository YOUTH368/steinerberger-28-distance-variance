/- SPDX-License-Identifier: MIT -/
import UniqueDGe33Borel
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The native dimension-at-least-33 Borel optimizer theorem directly gives
the actual shared canonical shell statement, including all positive finite
volume regions, without any separate branch hypothesis. -/
theorem canonicalShellAt_dim_ge33
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 33 ≤ Module.finrank ℝ E) :
    CanonicalShellAt (E:=E) v := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  exact DistanceVarianceSet.prescribed_volume_dim_ge33_canonical_shell_evariance
    (E:=E) v hv hvt hd

#print axioms canonicalShellAt_dim_ge33
end ShellCanonicalIso
