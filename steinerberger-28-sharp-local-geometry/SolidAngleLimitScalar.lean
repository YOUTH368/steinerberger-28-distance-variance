/- SPDX-License-Identifier: MIT -/
import SolidAngleNormalizedBounds
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
namespace SharpMomentGeometry
open OutwardTopGraph

/-- Leading normalized volume of an annulus of radii a,b in m transverse
dimensions, including the radial unit-ball factor 1/(m+1). -/
def coneLeadingCoefficient (m:ℕ) (T τ:ℝ) : ℝ :=
  (calibratedNegativeOuterRadius T τ^m-calibratedNegativeInnerRadius T τ^m)/(m+1)

theorem continuous_coneLeadingCoefficient (m:ℕ) (T:ℝ) :
    Continuous (coneLeadingCoefficient m T) := by
  unfold coneLeadingCoefficient
  exact ((continuous_negative_outer_radius T).pow m).sub
    ((continuous_negative_inner_radius T).pow m) |>.div_const _

/-- For each positive interior level and tolerance, nearby tightened and
relaxed levels have almost identical leading volume coefficients. -/
theorem coneLeadingCoefficient_nearby (m:ℕ) {T τ ε:ℝ}
    (hτ:0<τ) (hτD:τ<calibratedNegativeDepth T) (hε:0<ε) :
    ∃ η:ℝ,0<η ∧ 0<τ-η ∧ τ+η<calibratedNegativeDepth T ∧
      |coneLeadingCoefficient m T (τ+η)-coneLeadingCoefficient m T τ|<ε ∧
      |coneLeadingCoefficient m T (τ-η)-coneLeadingCoefficient m T τ|<ε := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((continuous_coneLeadingCoefficient m T).continuousAt (x:=τ)) ε hε
  let η := min (δ/2) (min (τ/2) ((calibratedNegativeDepth T-τ)/2))
  have hη : 0<η := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hηδ : η≤δ/2 := min_le_left _ _
  have hητ : η≤τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηD : η≤(calibratedNegativeDepth T-τ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hplus : dist (τ+η) τ<δ := by
    rw [Real.dist_eq,show τ+η-τ=η by ring,abs_of_pos hη]
    linarith
  have hminus : dist (τ-η) τ<δ := by
    rw [Real.dist_eq,show τ-η-τ= -η by ring,abs_neg,abs_of_pos hη]
    linarith
  have hp := hc hplus
  have hm := hc hminus
  rw [Real.dist_eq] at hp hm
  exact ⟨η,hη,by linarith,by linarith,hp,hm⟩

/-- Rescaled endpoint a/(1-τh) tends to the fixed a as h tends to zero. -/
theorem rescaled_ray_radius_tendsto {ι:Type*} {l:Filter ι} (H:ι→ℝ)
    (hH:Tendsto H l (𝓝 0)) (a τ:ℝ) :
    Tendsto (fun i=>a/(1-τ*H i)) l (𝓝 a) := by
  have hC : ContinuousAt (fun h:ℝ=>a/(1-τ*h)) 0 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  simpa [Function.comp_def] using hC.tendsto.comp hH

/-- Reduced slope with rescaled endpoint tends to the unscaled radius. -/
theorem reduced_rescaled_radius_tendsto {ι:Type*} {l:Filter ι} (H:ι→ℝ)
    (hH:Tendsto H l (𝓝 0)) (a τ:ℝ) :
    Tendsto (fun i=>reducedRaySlope (H i) (a/(1-τ*H i))) l (𝓝 a) := by
  have hA := rescaled_ray_radius_tendsto H hH a τ
  have hhPow := hH.mul (hA.pow 2)
  have hDen : Tendsto (fun i=>Real.sqrt (1-H i*(a/(1-τ*H i))^2)) l (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hhPow
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  unfold reducedRaySlope
  simpa [Pi.div_def] using hA.div hDen one_ne_zero

/-- Simultaneous lower and upper bound coefficient limits with fixed
rescaled annular endpoints as the Hausdorff scale tends to zero. -/
theorem coneBoundCoefficients_tendsto {ι:Type*} {l:Filter ι} (H:ι→ℝ)
    (hH:Tendsto H l (𝓝 0)) (m:ℕ) (a b τ:ℝ) :
    Tendsto (fun i=>
      (Real.sqrt (1-H i*(b/(1-τ*H i))^2))^(m+1)/(m+1)*
      (reducedRaySlope (H i) (b/(1-τ*H i))^m-
       reducedRaySlope (H i) (a/(1-τ*H i))^m)) l
      (𝓝 ((b^m-a^m)/(m+1))) ∧
    Tendsto (fun i=>1/(m+1)*
      (reducedRaySlope (H i) (b/(1-τ*H i))^m-
       reducedRaySlope (H i) (a/(1-τ*H i))^m)) l
      (𝓝 ((b^m-a^m)/(m+1))) := by
  have hA := reduced_rescaled_radius_tendsto H hH a τ
  have hB := reduced_rescaled_radius_tendsto H hH b τ
  have hDiff := (hB.pow m).sub (hA.pow m)
  have hC := rescaled_ray_radius_tendsto H hH b τ
  have hHP := hH.mul (hC.pow 2)
  have hDen : Tendsto (fun i=>Real.sqrt (1-H i*(b/(1-τ*H i))^2)) l (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hHP
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hLo := ((hDen.pow (m+1)).div_const (m+1:ℝ)).mul hDiff
  have hHi := (tendsto_const_nhds (x:=1/(m+1:ℝ))).mul hDiff
  have hEq : 1/(m+1:ℝ)*(b^m-a^m)=(b^m-a^m)/(m+1:ℝ) := by ring
  rw [←hEq]
  exact ⟨by simpa using hLo,hHi⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.continuous_coneLeadingCoefficient
#print axioms SharpMomentGeometry.coneLeadingCoefficient_nearby
#print axioms SharpMomentGeometry.rescaled_ray_radius_tendsto
#print axioms SharpMomentGeometry.reduced_rescaled_radius_tendsto
#print axioms SharpMomentGeometry.coneBoundCoefficients_tendsto
