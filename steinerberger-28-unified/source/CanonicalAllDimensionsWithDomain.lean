/- SPDX-License-Identifier: MIT -/
import CanonicalLineMaster
import CanonicalPlanarNative
import CanonicalThreeNative
import CanonicalFourNative
import CanonicalLowEvenNativeFullGroupedDraft
import CanonicalLowOddAndAllGroupedDraft
import MiddleEvenGeometricWithCanonical
import CanonicalGe33Native
import CompletedMainFromUnit
import CanonicalDomainInfimum
import DimensionDispatch

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual positive-dimension optimizer dispatch across the disjoint
native dimension classes. -/
theorem canonicalShapeAt_all_dim
    (hd : 0 < Module.finrank ℝ E)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalShapeAt (E:=E) v := by
  rcases positive_dimension_partition (Module.finrank ℝ E) hd with h | h | h | h | h
  · apply canonicalShapeAt_of_dimension_cases v hv hvt
    · intro _
      rcases h with h|h|h|h
      · exact canonicalBallAt_dim_one v hv hvt h
      · exact canonicalBallAt_dim_two v hv hvt h
      · exact canonicalBallAt_dim_three v hv hvt h
      · exact canonicalBallAt_dim_four v hv hvt h
    · intro hhigh
      omega
  · apply canonicalShapeAt_of_dimension_cases v hv hvt
    · intro hlow
      omega
    · intro _
      exact canonicalShellAt_dim_low_even v hv hvt h.1 h.2.1 h.2.2
  · obtain ⟨k,hlo,hhi,hk⟩ := h
    apply canonicalShapeAt_of_dimension_cases v hv hvt
    · intro hlow
      omega
    · intro _
      exact canonicalShellAt_dim_odd_5_31 v hv hvt hlo hhi hk
  · apply canonicalShapeAt_of_dimension_cases v hv hvt
    · intro hlow
      omega
    · intro _
      exact canonicalShellAt_dim_middle_even v hv hvt h.1 h.2.1 h.2.2
  · apply canonicalShapeAt_of_dimension_cases v hv hvt
    · intro hlo
      omega
    · intro _
      exact canonicalShellAt_dim_ge33 v hv hvt h

/-- Intended unconditional actual all-dimension main endpoint, once the
preceding native dispatch is compiled. -/
theorem fixedVolumeCompletedMain_all_dim
    (hd : 0 < Module.finrank ℝ E) :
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
  exact fixedVolumeCompletedMain_of_unit hd
    (canonicalShapeAt_all_dim hd 1 one_ne_zero ENNReal.one_ne_top)

/-- Intended literal original open connected domain infimum, equal to the
full completed-Lebesgue infimum and actually attained. -/
theorem fixedDomainValue_all_dim (hd : 0 < Module.finrank ℝ E)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedDomainValue (E:=E) v = fixedSharpCompletedValue (E:=E) v ∧
      ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ (volume : Measure E) U=v ∧
        pairExtendedVariance (fixedUniform v U)=fixedDomainValue (E:=E) v :=
  fixedDomainValue_eq_of_canonical hd v hv hvt
    (canonicalShapeAt_all_dim hd v hv hvt)

#print axioms fixedDomainValue_all_dim
#print axioms canonicalShapeAt_all_dim
#print axioms fixedVolumeCompletedMain_all_dim
end ShellCanonicalIso
