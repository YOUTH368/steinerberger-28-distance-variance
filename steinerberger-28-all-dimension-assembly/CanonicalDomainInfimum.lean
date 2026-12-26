/- SPDX-License-Identifier: MIT -/
import CanonicalOpenDomains
import UnitSharpCompleted
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The literal original domain infimum of actual extended variance,
with openness and connectedness required. -/
def fixedDomainValue (v : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ U : Set E, IsOpen U ∧ IsConnected U ∧
    (volume : Measure E) U=v ∧ pairExtendedVariance (fixedUniform v U)=c}

/-- The paper's stronger completed-measurable optimization and the
original open connected domain optimization have exactly the same
attained infimum, once actual Borel canonical classification is known. -/
theorem fixedDomainValue_eq_of_canonical
    (hd : 0<Module.finrank ℝ E) (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞)
    (h : CanonicalShapeAt (E:=E) v) :
    fixedDomainValue (E:=E) v = fixedSharpCompletedValue (E:=E) v ∧
      ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ (volume : Measure E) U=v ∧
        pairExtendedVariance (fixedUniform v U)=fixedDomainValue (E:=E) v := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) hd
  obtain ⟨U,hUo,hUc,hUV,hmin⟩ := openDomainAttainment_of_canonical v hv hvt h
  have hUval : fixedSharpCompletedValue (E:=E) v=pairExtendedVariance (fixedUniform v U) := by
    rw [fixedSharpCompletedValue_eq]
    exact fixedSharpValue_eq_of_min v U hUo.measurableSet hUV
      (fun T hTm hTV=>hmin T hTm.nullMeasurableSet hTV)
  have hDomain : fixedDomainValue (E:=E) v=pairExtendedVariance (fixedUniform v U) := by
    unfold fixedDomainValue
    apply le_antisymm
    · exact sInf_le ⟨U,hUo,hUc,hUV,rfl⟩
    · apply le_sInf
      rintro c ⟨T,hTo,hTc,hTV,rfl⟩
      exact hmin T hTo.measurableSet.nullMeasurableSet hTV
  exact ⟨hDomain.trans hUval.symm,⟨U,hUo,hUc,hUV,hDomain.symm⟩⟩

#print axioms fixedDomainValue_eq_of_canonical
end ShellCanonicalIso
