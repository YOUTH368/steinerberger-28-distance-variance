/- SPDX-License-Identifier: MIT -/
import MiddleOddGeometric
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct extraction of the actual canonical shell optimizer theorem
in odd dimensions 13 through 31 from the exact native proof. -/
theorem canonicalShellAt_dim_middle_odd
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {k : ℕ} (hlo : 6 ≤ k) (hhi : k ≤ 15)
    (hd : Module.finrank ℝ E = 2*k+1) :
    CanonicalShellAt (E:=E) v := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨_,_,_,_,a,b,ha,hab,_,_,hB,hmin,hclass⟩ :=
    VarianceShellSeries.prescribed_volume_middle_odd_canonical_shell_evariance
      (E:=E) hlo hhi hd v hv hvt
  exact ⟨a,b,ha,hab,hB,hmin,hclass⟩

#print axioms canonicalShellAt_dim_middle_odd
end ShellCanonicalIso
