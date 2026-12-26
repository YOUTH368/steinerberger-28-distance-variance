/- SPDX-License-Identifier: MIT -/
import CanonicalUnitShape
import UnitSharpCompleted

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The paper-level, completed-Lebesgue sharp shape and value conclusion
from the actual canonical Borel classification at physical unit volume.
This retains precisely that single classification premise, which must be
instantiated independently by the native dimension-case theorems. -/
theorem fixedVolumeCompletedMain_of_unit
    (hd : 0 < Module.finrank ℝ E) (h : CanonicalShapeAt (E:=E) 1) :
    ∃ c : ℝ, 0 < c ∧ c = (fixedSharpCompletedValue (E:=E) 1).toReal ∧
      ∀ v : ℝ≥0∞, v ≠ 0 → v ≠ ∞ →
      fixedSharpCompletedValue (E:=E) v =
        ENNReal.ofReal (c * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
        (a = 0 ↔ Module.finrank ℝ E ≤ 4) ∧
        fixedCompetitor v (squaredShell (E:=E) a b) ∧
        pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) =
          ENNReal.ofReal (c * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ∧
        (∀ S : Set E, NullMeasurableSet S (volume : Measure E) →
          (volume : Measure E) S = v →
          ENNReal.ofReal (c * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ≤
            pairExtendedVariance (fixedUniform v S) ∧
          (pairExtendedVariance (fixedUniform v S) =
            ENNReal.ofReal (c * v.toReal^(2/(Module.finrank ℝ E:ℝ))) ↔
            ∃ z : E, S =ᵐ[(volume : Measure E)]
              (fun x : E => x-z) ⁻¹' squaredShell a b)) ∧
        (∀ S : Set E, NullMeasurableSet S (volume : Measure E) →
          (volume : Measure E) S = v → 5 ≤ Module.finrank ℝ E →
          pairExtendedVariance (fixedUniform v S) =
            ENNReal.ofReal (c * v.toReal^(2/(Module.finrank ℝ E:ℝ))) →
          ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) hd
  obtain ⟨hc,hs⟩ := fixedSharpCompletedValue_scale_of_canonical_unit hd h
  refine ⟨(fixedSharpCompletedValue (E:=E) 1).toReal,hc,rfl,?_⟩
  intro v hv hvt
  have hvshape := canonicalShapeAt_of_unit hd h v hv hvt
  obtain ⟨a,b,ha,hab,hphase,hB,hpos,hfin,hmin,hnc⟩ :=
    canonicalShapeAt_completed_exact_value_iff v hv hvt hvshape
  have hval := (hs v hv hvt).1
  have hBval := fixedSharpValue_eq_of_min v (squaredShell (E:=E) a b)
    hB.1 hB.2.1 (fun U hUm hUV => (hmin U hUm.nullMeasurableSet hUV).1)
  rw [←fixedSharpCompletedValue_eq] at hBval
  rw [hval] at hBval
  refine ⟨hval,a,b,ha,hab,hphase,hB,hBval.symm,?_,?_⟩
  · intro S hS hSV
    rw [hBval]
    exact hmin S hS hSV
  · intro S hS hSV hd' heq
    rw [hBval] at heq
    exact hnc S hS hSV hd' heq

#print axioms fixedVolumeCompletedMain_of_unit
end ShellCanonicalIso
