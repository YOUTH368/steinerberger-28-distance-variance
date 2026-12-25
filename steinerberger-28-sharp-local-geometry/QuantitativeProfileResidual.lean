/- SPDX-License-Identifier: MIT -/
import OutwardAmbientUniformResidual
import CalibratedNegativeDimension
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit dimension-dependent coefficient in the truncated uniform
profile coercivity inequality. The exponent d+1 is the transverse
dimension plus two from the L² residual. No optimality is asserted. -/
def profileResidualCoercivity (e:E) : ℝ :=
  let m := Module.finrank ℝ E-1
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let A := profileLipschitzBound m T
  outwardVolumeRatio e/(4*(4*(A+1))^m)

theorem profileResidualCoercivity_pos (e:E) (hd:2≤Module.finrank ℝ E) :
    0<profileResidualCoercivity e := by
  let m := Module.finrank ℝ E-1
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  have hm : 0<m := by unfold m; omega
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hA := profileLipschitzBound_pos m hm hT
  have hW : 0<outwardVolumeRatio e := by
    unfold outwardVolumeRatio
    exact div_pos
      (ENNReal.toReal_pos (measure_closedBall_pos volume (0:(ℝ∙e)ᗮ) zero_lt_one).ne' measure_closedBall_lt_top.ne)
      (ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne)
  unfold profileResidualCoercivity
  change 0<outwardVolumeRatio e/(4*(4*(profileLipschitzBound m T+1))^m)
  positivity

theorem profileResidualCoercivity_direction_independent (e f:E) (he:‖e‖=1) (hf:‖f‖=1) :
    profileResidualCoercivity e=profileResidualCoercivity f := by
  unfold profileResidualCoercivity outwardVolumeRatio
  rw [transverse_volume_independent e f he hf]

/-- Actual pointwise residual coercivity on the full calibrated disk.
A uniform profile error of size t≤1 costs at least c_d t^(d+1) in the
normalized Haar L² residual. This finite-scale inequality does not use
a sequential or compactness argument for the competitor family. -/
theorem axisTopResidual_quantitative_truncated
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K)
    (x:(ℝ∙e)ᗮ) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    profileResidualCoercivity e *
      (min |axisTopDeviation K e he h x| 1)^(Module.finrank ℝ E+1)≤
      axisTopResidual K e he h := by
  let m := Module.finrank ℝ E-1
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let A := profileLipschitzBound m T
  let t := min |axisTopDeviation K e he h x| 1
  have ht0 : 0≤t := le_min (abs_nonneg _) zero_le_one
  have ht1 : t≤1 := min_le_right _ _
  have htDev : t≤|axisTopDeviation K e he h x| := min_le_left _ _
  have hm : 0<m := by unfold m; omega
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 := calibratedRadius_sq_gt_two hd0
  have hT1 : 1≤T := by nlinarith
  have hA : 0<A := profileLipschitzBound_pos m hm hT
  by_cases ht:t=0
  · change profileResidualCoercivity e*t^(Module.finrank ℝ E+1)≤_
    rw [ht,zero_pow (by omega : Module.finrank ℝ E+1≠0),mul_zero]
    exact axisTopResidual_nonneg K e he h
  · have htpos : 0<t := lt_of_le_of_ne ht0 (Ne.symm ht)
    let ρ := t/(4*(A+1))
    have hρ : 0<ρ := by unfold ρ; positivity
    have hρT : ρ≤T := by
      have H : ρ≤1:= by
        unfold ρ
        apply (div_le_one (by positivity)).2
        linarith only [ht1,hA]
      exact H.trans hT1
    have hρeq : ρ*(4*(A+1))=t := by unfold ρ; field_simp
    have hρsmall : 2*ρ*A≤t/2 := by nlinarith only [hρeq,hρ.le]
    have hLow := axisTopResidual_lower_of_large K hc hcv hd e he hh hhsmall hinner houter hapex
      htpos hρ hρT hρsmall x hx htDev
    change (t/2)^2*ρ^m*outwardVolumeRatio e≤axisTopResidual K e he h at hLow
    have hExp : Module.finrank ℝ E+1=m+2 := by unfold m; omega
    change profileResidualCoercivity e*t^(Module.finrank ℝ E+1)≤_
    rw [hExp]
    calc
      _ = (t/2)^2*ρ^m*outwardVolumeRatio e := by
        unfold profileResidualCoercivity
        change outwardVolumeRatio e/(4*(4*(A+1))^m)*t^(m+2)=_
        unfold ρ
        simp only [pow_add,div_pow]
        field_simp [show (4*(A+1))^m≠0 by positivity]
        ring
      _ ≤ _ := hLow

end SharpMomentGeometry
#print axioms SharpMomentGeometry.profileResidualCoercivity_pos
#print axioms SharpMomentGeometry.profileResidualCoercivity_direction_independent
#print axioms SharpMomentGeometry.axisTopResidual_quantitative_truncated
