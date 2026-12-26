/- SPDX-License-Identifier: MIT -/
import CanonicalGe33Native
import CompletedMainFromUnit

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual native high-dimensional shell theorem, with the classification
of every fixed-volume optimum up to translation and equality a.e. -/
theorem canonicalShapeAt_dim_ge33 (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 33 ≤ Module.finrank ℝ E) : CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro hl
    omega
  · intro _
    exact canonicalShellAt_dim_ge33 v hv hvt hd

/-- Completed-Lebesgue actual fixed-volume sharp minimum in dimensions at
least 33, with a positive dimension-only coefficient, attainment, equality
classification, and no convex representative. No classification assumption. -/
theorem fixedVolumeCompletedMain_dim_ge33
    (hd : 33 ≤ Module.finrank ℝ E) :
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
          ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) :=
  fixedVolumeCompletedMain_of_unit (E:=E) (by omega)
    (canonicalShapeAt_dim_ge33 (E:=E) 1 one_ne_zero ENNReal.one_ne_top hd)

#print axioms canonicalShapeAt_dim_ge33
#print axioms fixedVolumeCompletedMain_dim_ge33
end ShellCanonicalIso
