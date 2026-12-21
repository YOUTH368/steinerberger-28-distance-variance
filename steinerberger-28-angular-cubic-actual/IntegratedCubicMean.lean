/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

set_option warningAsError true
noncomputable section
open MeasureTheory

namespace VarianceIntegratedCubic

/-- A one-sided pointwise mean error transfers to the squared weighted mean,
with an explicit bound involving only the integrated weight. -/
theorem squared_weighted_mean_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w m p : X → ℝ} (hw : Integrable w μ)
    (hm₀ : AEStronglyMeasurable m μ) (hp₀ : AEStronglyMeasurable p μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ w x ∧ 0 ≤ m x ∧ m x ≤ p x ∧ p x ≤ 1 ∧ p x - m x ≤ ε) :
    let W := ∫ x, w x ∂μ
    let M := ∫ x, w x * m x ∂μ
    let P := ∫ x, w x * p x ∂μ
    0 ≤ P^2-M^2 ∧ P^2-M^2 ≤ 2*ε*W^2 := by
  let W := ∫ x, w x ∂μ
  let M := ∫ x, w x * m x ∂μ
  let P := ∫ x, w x * p x ∂μ
  change 0 ≤ P^2-M^2 ∧ P^2-M^2 ≤ 2*ε*W^2
  have hiP : Integrable (fun x => w x * p x) μ := by
    refine hw.mono' (hw.aestronglyMeasurable.mul hp₀) ?_
    filter_upwards [hbound] with x ⟨hxw,hxm,hxmp,hxp,_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hxw (hxm.trans hxmp))]
    exact mul_le_of_le_one_right hxw hxp
  have hiM : Integrable (fun x => w x * m x) μ := by
    refine hw.mono' (hw.aestronglyMeasurable.mul hm₀) ?_
    filter_upwards [hbound] with x ⟨hxw,hxm,hxmp,hxp,_⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hxw hxm)]
    exact mul_le_of_le_one_right hxw (hxmp.trans hxp)
  have hM : 0 ≤ M := integral_nonneg_of_ae (hbound.mono fun _ h => mul_nonneg h.1 h.2.1)
  have hMP : M ≤ P := integral_mono_ae hiM hiP
    (hbound.mono fun _ h => mul_le_mul_of_nonneg_left h.2.2.1 h.1)
  have hPW : P ≤ W := integral_mono_ae hiP hw
    (hbound.mono fun _ h => mul_le_of_le_one_right h.1 h.2.2.2.1)
  have hE : P-M ≤ ε*W := by
    change (∫ x, w x * p x ∂μ) - (∫ x, w x * m x ∂μ) ≤ ε*(∫ x, w x ∂μ)
    rw [← integral_sub hiP hiM, ← integral_const_mul]
    refine integral_mono_ae (hiP.sub hiM) (hw.const_mul ε) ?_
    filter_upwards [hbound] with x ⟨hxw,_,_,_,hxE⟩
    calc
      w x * p x - w x * m x = (p x - m x)*w x := by ring
      _ ≤ ε*w x := mul_le_mul_of_nonneg_right hxE hxw
  have hpos : 0 ≤ P+M := by linarith
  have hsum : P+M ≤ 2*W := by linarith
  have hW : 0 ≤ W := by linarith
  rw [show P^2-M^2=(P-M)*(P+M) by ring]
  refine ⟨mul_nonneg (sub_nonneg.mpr hMP) hpos, ?_⟩
  calc
    _ ≤ (ε*W)*(2*W) := mul_le_mul hE hsum hpos (mul_nonneg hε hW)
    _ = _ := by ring

#print axioms squared_weighted_mean_error
end VarianceIntegratedCubic
