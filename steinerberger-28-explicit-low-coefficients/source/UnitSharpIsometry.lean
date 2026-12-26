/- SPDX-License-Identifier: MIT -/
import UnitSharpValue
import CanonicalModelDispatch

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

/-- Pullback of Borel competitors preserves their actual objective values and
physical volumes exactly, so the extended infima compare. -/
theorem fixedSharpValue_le_isometry (L : E ≃ₗᵢ[ℝ] F)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=E) v ≤ fixedSharpValue (E:=F) v := by
  unfold fixedSharpValue
  apply le_sInf
  rintro c ⟨S,hSm,hSV,rfl⟩
  have hPV : (volume : Measure E) (L ⁻¹' S) = v := by
    rw [L.measurePreserving.measure_preimage hSm.nullMeasurableSet, hSV]
  apply sInf_le
  exact ⟨L ⁻¹' S,hSm.preimage L.continuous.measurable,hPV,
    (fixedValue_preimage L v hv hvt S hSm hSV).symm⟩

theorem fixedSharpValue_eq_isometry (L : E ≃ₗᵢ[ℝ] F)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=E) v = fixedSharpValue (E:=F) v :=
  le_antisymm (fixedSharpValue_le_isometry L v hv hvt)
    (fixedSharpValue_le_isometry L.symm v hv hvt)

/-- The sharp extended infimum depends on the dimension, not on the choice
of finite-dimensional real Hilbert-space model. No optimizer hypothesis. -/
theorem fixedSharpValue_eq_finrank (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=E) v = fixedSharpValue (E:=F) v :=
  fixedSharpValue_eq_isometry (sameFinrankIsometry hd) v hv hvt

theorem unitSharpCoefficient_eq_finrank (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    (fixedSharpValue (E:=E) 1).toReal = (fixedSharpValue (E:=F) 1).toReal := by
  rw [fixedSharpValue_eq_finrank hd 1 one_ne_zero ENNReal.one_ne_top]

end ShellCanonicalIso
#print axioms ShellCanonicalIso.fixedSharpValue_le_isometry
#print axioms ShellCanonicalIso.fixedSharpValue_eq_isometry
#print axioms ShellCanonicalIso.fixedSharpValue_eq_finrank
#print axioms ShellCanonicalIso.unitSharpCoefficient_eq_finrank
