/- SPDX-License-Identifier: MIT -/
import CanonicalLowOddAndAllGroupedDraft
import CompletedMainFromUnit
import CanonicalDomainInfimum

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Odd native canonical attained shape, fixed positive finite volume. -/
theorem canonicalShapeAt_dim_odd_5_31
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 15) (hd : Module.finrank ℝ E = 2*k+1) :
    CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro hl
    omega
  · intro _
    exact canonicalShellAt_dim_odd_5_31 v hv hvt hlo hhi hd

/-- Completed-Lebesgue actual fixed-volume sharp minimum in
odd dimensions 5 through 31, with a positive dimension-only coefficient, attainment, equality
classification, and no convex representative. No classification assumption. -/
theorem fixedVolumeCompletedMain_dim_odd_5_31
    {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 15) (hd : Module.finrank ℝ E = 2*k+1) :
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
    (canonicalShapeAt_dim_odd_5_31 (E:=E) 1 one_ne_zero ENNReal.one_ne_top hlo hhi hd)

/-- Literal open connected domain infimum agrees with completed-measurable
sharp value, attained at every positive finite volume in odd dimensions 5–31. -/
theorem fixedDomainValue_dim_odd_5_31
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    {k : ℕ} (hlo : 2 ≤ k) (hhi : k ≤ 15) (hd : Module.finrank ℝ E = 2*k+1) :
    fixedDomainValue (E:=E) v = fixedSharpCompletedValue (E:=E) v ∧
      ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ (volume : Measure E) U = v ∧
        pairExtendedVariance (fixedUniform v U) = fixedDomainValue (E:=E) v :=
  fixedDomainValue_eq_of_canonical (by omega) v hv hvt
    (canonicalShapeAt_dim_odd_5_31 v hv hvt hlo hhi hd)

#print axioms fixedDomainValue_dim_odd_5_31
#print axioms canonicalShapeAt_dim_odd_5_31
#print axioms fixedVolumeCompletedMain_dim_odd_5_31
end ShellCanonicalIso
