/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace OutwardTopGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact unnormalized Haar dilation of an integral over a ball, for an
arbitrary integrableOn function (no global continuity assumption). -/
theorem setIntegral_closedBall_dilation (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E→ℝ) {c T:ℝ} (hc : 0<c)
    (hf : IntegrableOn f (closedBall (0:E) (c*T)) μ) :
    (∫ y in closedBall (0:E) (c*T), f y ∂μ) =
      c^(Module.finrank ℝ E)*(∫ x in closedBall (0:E) T, f (c•x) ∂μ) := by
  let B := closedBall (0:E) T
  let C := closedBall (0:E) (c*T)
  let g := C.indicator f
  let D : E→E := fun x => c•x
  let w := c^(Module.finrank ℝ E)
  have hw : 0<w := pow_pos hc _
  have hC : MeasurableSet C := isClosed_closedBall.measurableSet
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hg : Integrable g μ := (integrable_indicator_iff hC).2 hf
  have hD : Measurable D := by unfold D; fun_prop
  have hmap : μ.map D = ENNReal.ofReal w⁻¹ • μ := by
    unfold D w
    rw [Measure.map_addHaar_smul μ hc.ne',abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]
  have hgi : Integrable g (μ.map D) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hInt : (∫ x, g (D x) ∂μ) = w⁻¹*(∫ y,g y ∂μ) := by
    rw [← integral_map hD.aemeasurable hgi.aestronglyMeasurable,hmap,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hw.le),smul_eq_mul]
  have hpre (x:E) : D x∈C ↔ x∈B := by
    unfold C B D
    rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos hc]
    exact ⟨fun hh => le_of_mul_le_mul_left hh hc,fun hh => mul_le_mul_of_nonneg_left hh hc.le⟩
  have hEq (x:E) : g (D x)=B.indicator (fun x => f (D x)) x := by
    by_cases hx:x∈B
    · rw [show g (D x)=f (D x) from indicator_of_mem ((hpre x).mpr hx) _, indicator_of_mem hx]
    · rw [show g (D x)=0 from indicator_of_notMem (fun h=>hx ((hpre x).mp h)) _,
        indicator_of_notMem hx]
  simp_rw [hEq] at hInt
  rw [integral_indicator hB] at hInt
  change (∫ y in C, f y ∂μ)=w*(∫ x in B, f (D x) ∂μ)
  rw [←integral_indicator hC]
  change (∫ y,g y ∂μ)= _
  rw [hInt,mul_inv_cancel_left₀ hw.ne']

end OutwardTopGraph
#print axioms OutwardTopGraph.setIntegral_closedBall_dilation
