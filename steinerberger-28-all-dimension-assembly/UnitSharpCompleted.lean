/- SPDX-License-Identifier: MIT -/
import UnitSharpValue
import CanonicalCompletedMeasurable

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp extended infimum over the genuinely completed Lebesgue measurable
regions, including ones without a Borel representative literally equal to them. -/
def fixedSharpCompletedValue (v : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ S : Set E, NullMeasurableSet S (volume : Measure E) ∧
    (volume : Measure E) S = v ∧ pairExtendedVariance (fixedUniform v S) = c}

/-- Enlarging the Borel class to completed Lebesgue measurable sets does not
change the objective range or infimum, without any optimization premise. -/
theorem fixedSharpCompletedValue_eq (v : ℝ≥0∞) :
    fixedSharpCompletedValue (E:=E) v = fixedSharpValue (E:=E) v := by
  unfold fixedSharpCompletedValue fixedSharpValue
  apply le_antisymm
  · apply le_sInf
    rintro c ⟨S,hSm,hSV,rfl⟩
    exact sInf_le ⟨S,hSm.nullMeasurableSet,hSV,rfl⟩
  · apply le_sInf
    rintro c ⟨S,hSm,hSV,rfl⟩
    obtain ⟨T,hTm,_,hTV,hμ⟩ := fixedUniform_borel_rep v S hSm
    rw [hSV] at hTV
    exact sInf_le ⟨T,hTm,hTV,congrArg pairExtendedVariance hμ⟩

/-- The actual sharp completed infimum is strictly positive and finite if
the canonical classification at that volume holds. -/
theorem fixedSharpCompletedValue_pos_finite_of_canonical
    (hd : 0 < Module.finrank ℝ E) (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (h : CanonicalShapeAt (E:=E) v) :
    0 < fixedSharpCompletedValue (E:=E) v ∧ fixedSharpCompletedValue (E:=E) v < ∞ := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ) hd
  obtain ⟨a,b,_,_,_,hB,hpos,hfin,hmin,_⟩ :=
    canonicalShapeAt_completed_exact_value_iff v hv hvt h
  have hC := fixedSharpValue_eq_of_min v (squaredShell (E:=E) a b)
    hB.1 hB.2.1 (fun U hUm hUV => (hmin U hUm.nullMeasurableSet hUV).1)
  rw [fixedSharpCompletedValue_eq, hC]
  exact ⟨hpos,hfin⟩

/-- Actual positive dimension-only coefficient of the completed Lebesgue
problem, conditional only on canonical classification at physical unit volume.
Every other prescribed positive finite volume attains the sharp infimum
and obeys the exact real scaling formula. -/
theorem fixedSharpCompletedValue_scale_of_canonical_unit
    (hd : 0 < Module.finrank ℝ E) (h : CanonicalShapeAt (E:=E) 1) :
    0 < (fixedSharpCompletedValue (E:=E) 1).toReal ∧
      ∀ v : ℝ≥0∞, v ≠ 0 → v ≠ ∞ →
        fixedSharpCompletedValue (E:=E) v =
          ENNReal.ofReal ((fixedSharpCompletedValue (E:=E) 1).toReal *
            v.toReal^(2/(Module.finrank ℝ E:ℝ))) ∧
        ∃ A : Set E, MeasurableSet A ∧ (volume : Measure E) A = v ∧
          pairExtendedVariance (fixedUniform v A) = fixedSharpCompletedValue (E:=E) v := by
  obtain ⟨hpos,hfin⟩ :=
    fixedSharpCompletedValue_pos_finite_of_canonical hd 1 one_ne_zero ENNReal.one_ne_top h
  refine ⟨ENNReal.toReal_pos hpos.ne' hfin.ne,?_⟩
  intro v hv hvt
  rw [fixedSharpCompletedValue_eq v, fixedSharpCompletedValue_eq 1]
  exact ⟨fixedSharpValue_real_coefficient_of_canonical_unit hd h v hv hvt,
    ((fixedSharpValue_scaling_of_canonical_unit hd h).2 v hv hvt).2⟩

end ShellCanonicalIso
#print axioms ShellCanonicalIso.fixedSharpCompletedValue_eq
#print axioms ShellCanonicalIso.fixedSharpCompletedValue_pos_finite_of_canonical
#print axioms ShellCanonicalIso.fixedSharpCompletedValue_scale_of_canonical_unit
