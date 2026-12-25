/- SPDX-License-Identifier: MIT -/
import CanonicalShapeValue
import CanonicalDilationSharp

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Infimum of the actual extended pair-distance variance over Borel regions
of prescribed physical volume. -/
def fixedSharpValue (v : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ S : Set E, MeasurableSet S ∧ (volume : Measure E) S = v ∧
    pairExtendedVariance (fixedUniform v S) = c}

theorem fixedSharpValue_eq_of_min (v : ℝ≥0∞) (B : Set E)
    (hBm : MeasurableSet B) (hBV : (volume : Measure E) B = v)
    (hmin : ∀ U : Set E, MeasurableSet U → (volume : Measure E) U = v →
      pairExtendedVariance (fixedUniform v B) ≤ pairExtendedVariance (fixedUniform v U)) :
    fixedSharpValue (E:=E) v = pairExtendedVariance (fixedUniform v B) := by
  unfold fixedSharpValue
  apply le_antisymm
  · exact sInf_le ⟨B, hBm, hBV, rfl⟩
  · apply le_sInf
    rintro c ⟨U, hUm, hUV, rfl⟩
    exact hmin U hUm hUV

/-- The dimension-dependent sharp coefficient is finite; the infimum at
every prescribed positive finite volume is attained and scales exactly.
Only the canonical unit-volume classification is an assumption. -/
theorem fixedSharpValue_scaling_of_canonical_unit
    (hd : 0 < Module.finrank ℝ E) (h : CanonicalShapeAt (E:=E) 1) :
    fixedSharpValue (E:=E) 1 < ∞ ∧ ∀ v : ℝ≥0∞, v ≠ 0 → v ≠ ∞ →
      fixedSharpValue (E:=E) v =
        ENNReal.ofReal (v.toReal^(2/(Module.finrank ℝ E:ℝ))) *
          fixedSharpValue (E:=E) 1 ∧
      ∃ A : Set E, MeasurableSet A ∧ (volume : Measure E) A = v ∧
        pairExtendedVariance (fixedUniform v A) = fixedSharpValue (E:=E) v := by
  obtain ⟨a,b,_,_,_,hB,hfin,hmin,_⟩ :=
    canonicalShapeAt_exact_value_iff (E:=E) 1 one_ne_zero ENNReal.one_ne_top h
  let B := squaredShell (E:=E) a b
  have hopt : ∀ U : Set E, MeasurableSet U → (volume : Measure E) U = 1 →
      pairExtendedVariance (fixedUniform 1 B) ≤ pairExtendedVariance (fixedUniform 1 U) :=
    fun U hUm hUV => (hmin U hUm hUV).1
  have hC := fixedSharpValue_eq_of_min 1 B hB.1 hB.2.1 hopt
  refine ⟨hC ▸ hfin, ?_⟩
  intro v hv hvt
  obtain ⟨A,hAm,hAV,hvalue,hAopt⟩ :=
    attained_fixedValue_scale_of_unit v hv hvt hd B hB.1 hB.2.1 hopt
  have hA := fixedSharpValue_eq_of_min v A hAm hAV hAopt
  refine ⟨?_, ⟨A,hAm,hAV,hA.symm⟩⟩
  rw [hA, hvalue, hC]

/-- The real coefficient c_d, as the finite unit-volume value, is independent
of the positive prescribed physical volume. -/
theorem fixedSharpValue_real_coefficient_of_canonical_unit
    (hd : 0 < Module.finrank ℝ E) (h : CanonicalShapeAt (E:=E) 1)
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=E) v =
      ENNReal.ofReal ((fixedSharpValue (E:=E) 1).toReal *
        v.toReal^(2/(Module.finrank ℝ E:ℝ))) := by
  obtain ⟨hc,hs⟩ := fixedSharpValue_scaling_of_canonical_unit hd h
  rw [(hs v hv hvt).1, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc.ne, mul_comm]

end ShellCanonicalIso
#print axioms ShellCanonicalIso.fixedSharpValue_eq_of_min
#print axioms ShellCanonicalIso.fixedSharpValue_scaling_of_canonical_unit
#print axioms ShellCanonicalIso.fixedSharpValue_real_coefficient_of_canonical_unit
