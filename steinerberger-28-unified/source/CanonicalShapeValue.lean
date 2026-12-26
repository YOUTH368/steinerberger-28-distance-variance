/- SPDX-License-Identifier: MIT -/
import CanonicalShapeMaster

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Convert the common actual Borel optimizer classification to a literal
finite sharp-value inequality and equality orbit, in every dimension
covered by CanonicalShapeAt. No alternate variance is defined. -/
theorem canonicalShapeAt_exact_value_iff (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (h : CanonicalShapeAt (E:=E) v) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      (a = 0 ↔ Module.finrank ℝ E ≤ 4) ∧
      fixedCompetitor v (squaredShell (E:=E) a b) ∧
      pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) < ∞ ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ≤
          pairExtendedVariance (fixedUniform v S) ∧
        (pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ↔
          ∃ z : E, S =ᵐ[(volume : Measure E)]
            (fun x : E => x-z) ⁻¹' squaredShell a b)) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        5 ≤ Module.finrank ℝ E →
        pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) →
        ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨a,b,ha,hab,hd,hB,hmin,hclass,hnc⟩ := h
  let B := squaredShell (E:=E) a b
  let μ := fixedUniform v B
  let _ := fixedUniform_probability v hv hvt B hB.2.1
  have hm : AEStronglyMeasurable (fun p : E × E => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hp := (memLp_two_iff_integrable_sq hm).2 hB.2.2
  have hfin : pairExtendedVariance μ < ∞ :=
    (ProbabilityTheory.evariance_lt_top_iff_memLp hm).2 hp
  refine ⟨a,b,ha,hab,hd,hB,hfin,?_,?_⟩
  · intro S hS hSv
    refine ⟨hmin S hS hSv,?_⟩
    constructor
    · intro heq
      exact (hclass S hS hSv).mp (fun T hT hTv => heq.le.trans (hmin T hT hTv))
    · intro ht
      have ho := (hclass S hS hSv).mpr ht
      exact le_antisymm (ho B hB.1 hB.2.1) (hmin S hS hSv)
  · intro S hS hSv hd' heq
    exact hnc S hS hSv hd' (fun T hT hTv => heq.le.trans (hmin T hT hTv))

end ShellCanonicalIso
#print axioms ShellCanonicalIso.canonicalShapeAt_exact_value_iff
