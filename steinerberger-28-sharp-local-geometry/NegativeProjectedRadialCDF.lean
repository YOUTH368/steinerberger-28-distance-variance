/- SPDX-License-Identifier: MIT -/
import MaskedMeasureSymmDiff
import AnnulusRadialCDF
import ActualNegativeProjectedTests
import ProjectedNegativeMeasurable
import ActualNegativeProjectedHaarVolume
import NegativeProjectedSymmDiffActual
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Symmetric-difference convergence implies convergence of every fixed
radial mask to the explicitly truncated annular Haar volume. -/
theorem moving_transverse_masked_volume_limit
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (S:(i:ι)→Set (ℝ∙e i)ᗮ) {a b r:ℝ} (ha:0≤a) (hab:a≤b) (hr:0≤r)
    (hSm:∀ᶠ i in l, MeasurableSet (S i))
    (hSf:∀ᶠ i in l, (volume:Measure (ℝ∙e i)ᗮ) (S i)≠∞)
    (hSym:Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ radialAnnulus a b)/
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0)) :
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i∩closedBall 0 r)/
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l
      (𝓝 (max 0 ((min b r)^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE := hSym.eventually (Iio_mem_nhds hε)
  filter_upwards [hSm,hSf,hE] with i hm hf hδ
  let F := (ℝ∙e i)ᗮ
  let μ : Measure F := volume
  let V := μ.real (closedBall 0 1)
  let A : Set F := radialAnnulus a b
  let B : Set F := closedBall 0 r
  have hV : 0<V := ENNReal.toReal_pos (measure_closedBall_pos volume (0:F) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hAm : MeasurableSet A := by unfold A; rw [radialAnnulus_eq_closedBall_sdiff_ball]; exact measurableSet_closedBall.diff measurableSet_ball
  have hAf : μ A≠∞ := by unfold A μ; rw [radialAnnulus_eq_closedBall_sdiff_ball]; exact measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hB := normalized_abs_measureReal_inter_sub_le_symmDiff (μ:=μ) hV hm hAm (show MeasurableSet B from measurableSet_closedBall) hf hAf
  have hFormula : μ.real (A∩B)/V = max 0 ((min b r)^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)) :=
    transverse_annulus_masked_volume (e i) (he i) hd ha hab hr
  rw [Real.dist_eq]
  change |μ.real (S i∩B)/V-max 0 ((min b r)^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1))|<ε
  rw [←hFormula]
  exact hB.trans_lt hδ

/-- The conditional radial distribution within the true projected region,
with total projected Haar mass as denominator. -/
theorem moving_transverse_conditional_radial_cdf
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (S:(i:ι)→Set (ℝ∙e i)ᗮ) {a b r:ℝ} (ha:0≤a) (hab:a<b) (hr:0≤r)
    (hSm:∀ᶠ i in l, MeasurableSet (S i))
    (hSf:∀ᶠ i in l, (volume:Measure (ℝ∙e i)ᗮ) (S i)≠∞)
    (hSym:Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i ∆ radialAnnulus a b)/
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0))
    (hVol:Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i)/
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l
      (𝓝 (b^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)))) :
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i∩closedBall 0 r)/
        (volume:Measure (ℝ∙e i)ᗮ).real (S i)) l
      (𝓝 (max 0 ((min b r)^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)) /
        (b^(Module.finrank ℝ E-1)-a^(Module.finrank ℝ E-1)))) := by
  have hMask := moving_transverse_masked_volume_limit hd e he S ha hab.le hr hSm hSf hSym
  have hMass := transverse_annulus_positive_radial_mass hd ha hab
  have H := hMask.div hVol hMass.ne'
  apply H.congr
  intro i
  let μ : Measure (ℝ∙e i)ᗮ := volume
  let V := μ.real (closedBall 0 1)
  have hV : 0<V := ENNReal.toReal_pos (measure_closedBall_pos volume (0:(ℝ∙e i)ᗮ) zero_lt_one).ne' measure_closedBall_lt_top.ne
  change (μ.real (S i∩closedBall 0 r)/V)/(μ.real (S i)/V)=μ.real (S i∩closedBall 0 r)/μ.real (S i)
  rw [div_div_div_cancel_right₀ hV.ne']

end OutwardTopGraph
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open OutwardTopGraph ConvexDistancePolar

/-- Actual conditional radial CDF of a subcritical inward deficiency
region in the unrestricted sharp class. No common orientation or
identification of the moving transverse spaces is needed. -/
theorem asymptotic_optimal_projected_negative_conditional_radial_cdf
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ r:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) (hr:0≤r) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let a:=calibratedNegativeInnerRadius T τ
    let b:=calibratedNegativeOuterRadius T τ
    let m:=Module.finrank ℝ E-1
    let S:=fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i∩closedBall 0 r)/
        (volume:Measure (ℝ∙e i)ᗮ).real (S i)) l (𝓝 (max 0 ((min b r)^m-a^m)/(b^m-a^m))) := by
  dsimp only
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hs := calibratedNegativeDimension_radius_spec hd0 hτ hτD
  refine moving_transverse_conditional_radial_cdf hd e he _ hs.1.le hs.2.1 hr ?_ ?_ ?_ ?_
  · filter_upwards [hPos] with i hp
    exact measurableSet_actual_projectedNegativeRadialSet (K i) (e i) (he i) (τ:=τ) hp
  · filter_upwards [hPos] with i hp
    exact (projectedNegativeRadialSet_volume_lt_top (closure (K i)) (e i) (he i) (τ:=τ) hp).ne
  · exact asymptotic_optimal_projected_negative_symmDiff_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD
  · exact asymptotic_optimal_projected_negative_haar_volume_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD

/-- Same actual radial conditional distribution in the symmetric sharp
class (one positively oriented representative hemisphere). -/
theorem symmetric_asymptotic_optimal_projected_negative_conditional_radial_cdf
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ r:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) (hr:0≤r) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let a:=calibratedNegativeInnerRadius T τ
    let b:=calibratedNegativeOuterRadius T τ
    let m:=Module.finrank ℝ E-1
    let S:=fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real (S i∩closedBall 0 r)/
        (volume:Measure (ℝ∙e i)ᗮ).real (S i)) l (𝓝 (max 0 ((min b r)^m-a^m)/(b^m-a^m))) := by
  dsimp only
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hs := calibratedNegativeDimension_radius_spec hd0 hτ hτD
  refine moving_transverse_conditional_radial_cdf hd e he _ hs.1.le hs.2.1 hr ?_ ?_ ?_ ?_
  · filter_upwards [hPos] with i hp
    exact measurableSet_actual_projectedNegativeRadialSet (K i) (e i) (he i) (τ:=τ) hp
  · filter_upwards [hPos] with i hp
    exact (projectedNegativeRadialSet_volume_lt_top (closure (K i)) (e i) (he i) (τ:=τ) hp).ne
  · exact symmetric_asymptotic_optimal_projected_negative_symmDiff_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD
  · exact symmetric_asymptotic_optimal_projected_negative_haar_volume_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD

end SharpMomentGeometry
#print axioms OutwardTopGraph.moving_transverse_masked_volume_limit
#print axioms OutwardTopGraph.moving_transverse_conditional_radial_cdf
#print axioms SharpMomentGeometry.asymptotic_optimal_projected_negative_conditional_radial_cdf
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_projected_negative_conditional_radial_cdf
