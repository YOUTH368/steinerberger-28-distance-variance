/- SPDX-License-Identifier: MIT -/
import OutwardLocalizedProductDefect
import OutwardHorizontalEnergy
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped Interval ENNReal
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Product-coordinate closed ball of radius 4√h around the unit apex,
intersected with the full symmetric difference. -/
def localProductPatch (K:Set (ℝ×E)) (h:ℝ) : Set (ℝ×E) :=
  ((K\ballSquared 1)∪(ballSquared 1\K)) ∩ {p | (p.1-1)^2+‖p.2‖^2≤16*h}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every vertical segment used by the calibrated lower bound lies in
the genuine local patch around the outward axis. -/
theorem vertical_segment_in_local_patch
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    {h T:ℝ} (hh:0<h) (hhsmall:h≤1/64) (_hT:0<T) (hT2:T^2≤4)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    {y:E} (hy:y∈closedBall 0 (Real.sqrt h*T))
    {z:ℝ} (hz:z∈Ioc (min (Real.sqrt (1-‖y‖^2)) (top K y))
      (max (Real.sqrt (1-‖y‖^2)) (top K y))) :
    (z,y)∈localProductPatch K h := by
  have hyN : ‖y‖≤Real.sqrt h*T := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hy2 : ‖y‖^2≤4*h := by
    have hs := pow_le_pow_left₀ (norm_nonneg y) hyN 2
    rw [mul_pow,Real.sq_sqrt hh.le] at hs
    nlinarith only [hs,mul_le_mul_of_nonneg_left hT2 hh.le]
  have hh2 := mul_le_mul_of_nonneg_left hhsmall hh.le
  have hyin : y∈closedBall 0 (1-h) := by
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg y) (by linarith : 0≤1-h)).mp
    nlinarith only [hy2,hhsmall,sq_nonneg h]
  have hy1 : ‖y‖≤1 := by nlinarith only [hy2,hhsmall,norm_nonneg y]
  have h0 := vertical_zero_mem K hinner hyin
  refine ⟨vertical_segment_in_symmetric_difference K hc hcv h0 hy1 z hz,?_⟩
  obtain ⟨hlo,hhi⟩ := top_sphere_sandwich K hc hinner houter hyin
  have hslo : 1-9*h≤Real.sqrt (1-‖y‖^2) := by
    apply (Real.le_sqrt (by linarith : 0≤1-9*h) (by nlinarith only [hy2,hhsmall] : 0≤1-‖y‖^2)).2
    nlinarith only [hy2,hh2,hhsmall,hh.le]
  have htoplo : 1-9*h≤top K y := by
    apply le_trans _ hlo
    apply (Real.le_sqrt (by linarith : 0≤1-9*h) (by nlinarith only [hy2,hhsmall,sq_nonneg h] : 0≤(1-h)^2-‖y‖^2)).2
    nlinarith only [hy2,hh2,hhsmall,hh.le]
  have hshi : Real.sqrt (1-‖y‖^2)≤1+h := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith,by nlinarith [sq_nonneg ‖y‖,hh.le]⟩
  have htophi : top K y≤1+h := by
    apply hhi.trans
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith,by nlinarith [sq_nonneg ‖y‖]⟩
  have hzlo : 1-9*h≤z := (le_min hslo htoplo).trans hz.1.le
  have hzhi : z≤1+h := hz.2.trans (max_le hshi htophi)
  have hdz : |z-1|≤9*h := abs_le.mpr ⟨by linarith,by linarith⟩
  have hd2 := pow_le_pow_left₀ (abs_nonneg _) hdz 2
  rw [sq_abs] at hd2
  change (z-1)^2+‖y‖^2≤16*h
  nlinarith only [hd2,hy2,hh2,hh.le]

/-- True weighted defect localized to the small apex ball already
contains the complete leading calibrated moment lower bound. -/
theorem local_product_patch_calibrated_lower
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (hm:0<Module.finrank ℝ E) {h T:ℝ}
    (hh:0<h) (hhsmall:h≤1/64) (hT:0<T) (hT2:T^2≤4)
    (hsafe:h*T^2<(1-h)^2) (herr:h*(1+2*T^2)≤1/2)
    (hcal:T^2/2=ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    h^(((Module.finrank ℝ E:ℝ)+4)/2)*
      ((volume:Measure E).real (closedBall (0:E) 1)*
        (8*T^(Module.finrank ℝ E)/(((Module.finrank ℝ E:ℝ)+1)^2*
          ((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4)))-
        (6*h*(1+2*T^2)^3)*T^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1)) ≤
      ∫ x:ℝ×E in localProductPatch K h, |x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ,hθ⟩ := exists_norm_eq (E:=E) (show (0:ℝ)≤1 by norm_num)
  have hh1 : h≤1/2 := by linarith
  have hB : MeasurableSet (ballSquared (E:=E) 1) :=
    (isClosed_le (show Continuous (fun p:ℝ×E=>p.1^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hS : MeasurableSet (localProductPatch K h) := by
    unfold localProductPatch
    exact ((hc.isClosed.measurableSet.diff hB).union (hB.diff hc.isClosed.measurableSet)).inter
      (isClosed_le (show Continuous (fun p:ℝ×E=>(p.1-1)^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hP := product_localized_defect_ge_horizontal_profile K hc hcv hh hh1 hsafe herr hinner houter hapex θ hθ
    (localProductPatch K h) hS inter_subset_left (fun y hy z hz=>
      vertical_segment_in_local_patch K hc hcv hh hhsmall hT hT2 hinner houter hy hz)
  exact (horizontal_calibrated_lower K hc hcv hm hh hh1 hT hsafe hcal hinner houter hapex).trans hP
end OutwardTopGraph
#print axioms OutwardTopGraph.vertical_segment_in_local_patch
#print axioms OutwardTopGraph.local_product_patch_calibrated_lower
