/- SPDX-License-Identifier: MIT -/
import CanonicalDilation

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- From an actual attained minimum at physical volume 1, dilation gives an
actual attained minimum at every positive finite volume v, with sharp value
exactly v^(2/d) times the original. All Borel competitors are included. -/
theorem attained_fixedValue_scale_of_unit (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 0 < Module.finrank ℝ E) (B : Set E) (hBm : MeasurableSet B)
    (hBV : (volume : Measure E) B = 1)
    (hopt : ∀ U : Set E, MeasurableSet U → (volume : Measure E) U = 1 →
      pairExtendedVariance (fixedUniform 1 B) ≤ pairExtendedVariance (fixedUniform 1 U)) :
    ∃ A : Set E, MeasurableSet A ∧ (volume : Measure E) A = v ∧
      pairExtendedVariance (fixedUniform v A) =
        ENNReal.ofReal (v.toReal^(2/(Module.finrank ℝ E:ℝ))) *
          pairExtendedVariance (fixedUniform 1 B) ∧
      ∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairExtendedVariance (fixedUniform v A) ≤ pairExtendedVariance (fixedUniform v T) := by
  let d := Module.finrank ℝ E
  let r := v.toReal^((d:ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (ENNReal.toReal_pos hv hvt) _
  have hrpow : r^d = v.toReal := Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hd.ne'
  have hrV : ENNReal.ofReal (r^d) = v := by rw [hrpow, ENNReal.ofReal_toReal hvt]
  have hv' : dilationMass (E:=E) r 1 = v := by
    unfold dilationMass
    rw [mul_one]
    exact hrV
  let A := dilatedSet r B
  have hAm : MeasurableSet A := hBm.preimage (measurable_const_smul _)
  have hAV : (volume : Measure E) A = v := by
    rw [show A = dilatedSet r B from rfl, volume_dilatedSet hr B, hBV, hv']
  have hAvalue := fixedValue_dilate hr 1 one_ne_zero ENNReal.one_ne_top B hBV
  rw [hv'] at hAvalue
  change pairExtendedVariance (fixedUniform v A) = _ at hAvalue
  have hr2 : r^2 = v.toReal^(2/(d:ℝ)) := by
    unfold r
    rw [← Real.rpow_mul_natCast ENNReal.toReal_nonneg]
    congr 1
    push_cast
    ring
  refine ⟨A,hAm,hAV,by simpa only [hr2] using hAvalue,?_⟩
  intro T hTm hTv
  let U : Set E := (fun x : E => r • x) ⁻¹' T
  have hUm : MeasurableSet U := hTm.preimage (measurable_const_smul _)
  have hUV : (volume : Measure E) U = 1 := by
    unfold U
    rw [Measure.addHaar_preimage_smul volume hr.ne', abs_of_pos (inv_pos.mpr (pow_pos hr _)),
      ENNReal.ofReal_inv_of_pos (pow_pos hr _), hrV, hTv, ENNReal.inv_mul_cancel hv hvt]
  have hback : dilatedSet r U = T := by
    ext x
    change r • (r⁻¹ • x) ∈ T ↔ x ∈ T
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hTvalue := fixedValue_dilate hr 1 one_ne_zero ENNReal.one_ne_top U hUV
  rw [hv', hback] at hTvalue
  rw [hAvalue, hTvalue]
  simpa only [mul_comm] using (mul_le_mul_left (hopt U hUm hUV) (ENNReal.ofReal (r^2)))

end ShellCanonicalIso
#print axioms ShellCanonicalIso.attained_fixedValue_scale_of_unit
