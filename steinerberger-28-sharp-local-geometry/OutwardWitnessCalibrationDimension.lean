/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessMomentLimit
import OutwardActualSharpMomentLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace OutwardTopGraph

/-- All calibrated cone slopes lie in the admissible uniform range. -/
theorem calibrated_cone_slope_range (m:ℕ) (hm:0<m) :
    0<calibratedConeSlope m ∧ 2<(calibratedConeSlope m)^2 ∧
      (calibratedConeSlope m)^2≤4 := by
  let U := calibratedConeRadius m
  let c := calibratedConeSlope m
  have hU : 0<U := by unfold U calibratedConeRadius; positivity
  have hU2 : U^2=2*((m:ℝ)+3)/((m:ℝ)+1) := by
    unfold U calibratedConeRadius
    rw [Real.sq_sqrt (by positivity)]
  have hUgt : 2<U^2 := by
    rw [hU2]
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).2
    linarith
  have hm1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hUle : U^2≤4 := by
    rw [hU2]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).2
    linarith
  have hU1 : 1≤U := by nlinarith
  have hU2' : U≤2 := by nlinarith
  have hc : 0<c := by unfold c calibratedConeSlope; positivity
  have hcU : U*c=1+U^2/2 := by unfold c calibratedConeSlope; change U*((1+U^2/2)/U)=_; field_simp
  have hδ : 0<U-c := by
    by_contra! hn
    have H := mul_nonpos_of_nonneg_of_nonpos hU.le hn
    rw [mul_sub,hcU,←pow_two] at H
    linarith
  have hcsq : (U-c)^2=c^2-2 := by nlinarith only [hcU]
  have hc2 : 2<c^2 := by nlinarith [sq_pos_of_pos hδ]
  have hcle : c≤2 := by
    change (1+U^2/2)/U≤2
    apply (div_le_iff₀ hU).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hU1) (sub_nonneg.mpr hU2')]
  exact ⟨hc,hc2,by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Ambient/transverse dimension and coefficient normalization agree exactly
with the lower theorem. No coordinate-dependent coefficient mismatch. -/
theorem calibrated_cone_ambient_coefficient (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) :
    let P := (ℝ∙e)ᗮ
    Module.finrank ℝ P+1=Module.finrank ℝ E ∧
    calibratedConeRadius (Module.finrank ℝ P)=calibratedRadius (Module.finrank ℝ E:ℝ) ∧
    calibratedConeMomentCoefficient P /
      (volume : Measure E).real (closedBall (0:E) 1)=outwardSharpMomentCoefficient e := by
  dsimp only
  let P := (ℝ∙e)ᗮ
  let m := Module.finrank ℝ P
  let d := Module.finrank ℝ E
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
  have hadd : m+1=d := by
    have h := (ℝ∙e).finrank_add_finrank_orthogonal
    dsimp [m,d,P]
    omega
  have hmc : (m:ℝ)+1=d := by exact_mod_cast hadd
  have hr : calibratedConeRadius m=calibratedRadius (d:ℝ) := by
    unfold calibratedConeRadius calibratedRadius
    rw [←hmc]
    congr 1
    ring
  refine ⟨hadd,hr,?_⟩
  have hm : m=d-1 := by omega
  have hD0 : (volume:Measure E).real (closedBall (0:E) 1)≠0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne).ne'
  unfold calibratedConeMomentCoefficient outwardSharpMomentCoefficient outwardVolumeRatio
  change ((volume:Measure P).real (closedBall (0:P) 1)*
    (8*(calibratedConeRadius m)^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))) /
    (volume:Measure E).real (closedBall (0:E) 1)=
    ((volume:Measure P).real (closedBall (0:P) 1)/(volume:Measure E).real (closedBall (0:E) 1))*
    (8*(calibratedRadius (d:ℝ))^(d-1)/((d:ℝ)^2*((d:ℝ)+1)*((d:ℝ)+3)))
  have hm2 : (m:ℝ)+2=(d:ℝ)+1 := by linarith
  have hm4 : (m:ℝ)+4=(d:ℝ)+3 := by linarith
  rw [hr,hmc,hm2,hm4,←hm]
  ring
end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_cone_slope_range
#print axioms OutwardTopGraph.calibrated_cone_ambient_coefficient
