/- SPDX-License-Identifier: MIT -/
import CanonicalShapeValue
import CanonicalPositiveValue

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A completed-Lebesgue-measurable competitor has a Borel representative
of the same volume and the same uniform probability law, with no moment
restriction. -/
theorem fixedUniform_borel_rep (v : ℝ≥0∞) (S : Set E)
    (hS : NullMeasurableSet S (volume : Measure E)) :
    ∃ T : Set E, MeasurableSet T ∧ T =ᵐ[(volume : Measure E)] S ∧
      (volume : Measure E) T = (volume : Measure E) S ∧
      fixedUniform v T = fixedUniform v S := by
  obtain ⟨T,_,hT,hTS⟩ := hS.exists_measurable_superset_ae_eq
  exact ⟨T,hT,hTS,measure_congr hTS,fixedUniform_congr v hTS⟩

variable [Nontrivial E]

/-- The sharp finite *positive* constant and complete optimizer iff
statement extend from Borel sets to completed Lebesgue measurable sets.
The only classification premise is the previously defined canonical
Borel assertion. This is an actual uniform law and extended variance. -/
theorem canonicalShapeAt_completed_exact_value_iff (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (h : CanonicalShapeAt (E:=E) v) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      (a = 0 ↔ Module.finrank ℝ E ≤ 4) ∧
      fixedCompetitor v (squaredShell (E:=E) a b) ∧
      0 < pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ∧
      pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) < ∞ ∧
      (∀ S : Set E, NullMeasurableSet S (volume : Measure E) → (volume : Measure E) S = v →
        pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ≤
          pairExtendedVariance (fixedUniform v S) ∧
        (pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ↔
          ∃ z : E, S =ᵐ[(volume : Measure E)]
            (fun x : E => x-z) ⁻¹' squaredShell a b)) ∧
      (∀ S : Set E, NullMeasurableSet S (volume : Measure E) → (volume : Measure E) S = v →
        5 ≤ Module.finrank ℝ E →
        pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) →
        ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨a,b,ha,hab,hd,hB,hfin,hmin,hnc⟩ := canonicalShapeAt_exact_value_iff v hv hvt h
  refine ⟨a,b,ha,hab,hd,hB,
    fixedUniform_extendedVariance_pos v hv hvt _ hB.2.1,hfin,?_,?_⟩
  · intro S hS hSv
    obtain ⟨T,hT,hTS,hTv,hμ⟩ := fixedUniform_borel_rep v S hS
    rw [hSv] at hTv
    rw [← hμ]
    obtain ⟨hl,he⟩ := hmin T hT hTv
    refine ⟨hl,he.trans ?_⟩
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,hTS.symm.trans hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,hTS.trans hz⟩
  · intro S hS hSv hd' heq K hK hKS
    obtain ⟨T,hT,hTS,hTv,hμ⟩ := fixedUniform_borel_rep v S hS
    rw [hSv] at hTv
    rw [← hμ] at heq
    exact hnc T hT hTv hd' heq K hK (hKS.trans hTS.symm)

#print axioms fixedUniform_borel_rep
#print axioms canonicalShapeAt_completed_exact_value_iff
end ShellCanonicalIso
