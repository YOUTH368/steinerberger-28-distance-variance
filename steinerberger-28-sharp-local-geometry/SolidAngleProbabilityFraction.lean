/- SPDX-License-Identifier: MIT -/
import TotalSolidAngleLimit
import InwardCapUniformDirection
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine uniform unit-ball volume fraction of the total angular
missing-direction sector, divided by the natural transverse scale.
The fraction is intrinsic and no longer depends on axis choice. -/
def scaledTotalSolidAngleFraction (C:Set E) (h τ:ℝ) : ℝ :=
  ((volume:Measure E).real (totalNegativeRayCone C h τ) /
    (volume:Measure E).real (closedBall 0 1)) /
      (Real.sqrt h)^(Module.finrank ℝ E-1)

/-- Fixed transverse to ambient unit-ball volume ratio. -/
def solidAngleUnitVolumeRatio (e:E) : ℝ :=
    (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1) /
    (volume:Measure E).real (closedBall 0 1)

theorem scaledTotalSolidAngleFraction_eq (C:Set E) (e e₀:E) (he:‖e‖=1) (he₀:‖e₀‖=1)
    {h τ:ℝ} (hh:0<h) :
    scaledTotalSolidAngleFraction C h τ =
      normalizedTotalNegativeRayConeVolume C e h τ*solidAngleUnitVolumeRatio e₀ := by
  have he' : e≠0 := by intro h; rw [h,norm_zero] at he; norm_num at he
  have hLdim : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he'
  have hRank : Module.finrank ℝ ((ℝ∙e)ᗮ)=Module.finrank ℝ E-1 := by
    have H := (ℝ∙e).finrank_add_finrank_orthogonal
    omega
  have hω := InwardCapMoment.transverse_volume_independent e e₀ he he₀
  have hV : 0<(volume:Measure E).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hW : 0<(volume:Measure ((ℝ∙e₀)ᗮ)).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:((ℝ∙e₀)ᗮ)) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hS : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  unfold scaledTotalSolidAngleFraction normalizedTotalNegativeRayConeVolume solidAngleUnitVolumeRatio
  rw [hRank,hω]
  field_simp

/-- Natural whole-solid-angle fraction limit, normalized by the unit
ambient ball rather than the transverse ball. -/
theorem asymptotic_optimal_total_solid_angle_fraction_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>scaledTotalSolidAngleFraction (closure (K i)) (unitHausdorff (K i)) τ) l
      (𝓝 (((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ))*solidAngleUnitVolumeRatio e₀)) := by
  dsimp only
  have hL := (asymptotic_optimal_total_solid_angle_volume_limit
    e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD).mul_const (solidAngleUnitVolumeRatio e₀)
  apply hL.congr'
  filter_upwards [hPos] with i hp
  exact (scaledTotalSolidAngleFraction_eq (closure (K i)) (e i) e₀ (he i) he₀ hp).symm

/-- Symmetric whole-solid-angle fraction limit has exactly the factor
two for the two antipodal sectors. -/
theorem symmetric_asymptotic_optimal_total_solid_angle_fraction_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>scaledTotalSolidAngleFraction (closure (K i)) (unitHausdorff (K i)) τ) l
      (𝓝 ((2*((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ)))*solidAngleUnitVolumeRatio e₀)) := by
  dsimp only
  have hL := (symmetric_asymptotic_optimal_total_solid_angle_volume_limit
    e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD).mul_const (solidAngleUnitVolumeRatio e₀)
  apply hL.congr'
  filter_upwards [hPos] with i hp
  exact (scaledTotalSolidAngleFraction_eq (closure (K i)) (e i) e₀ (he i) he₀ hp).symm

end SharpMomentGeometry
#print axioms SharpMomentGeometry.scaledTotalSolidAngleFraction_eq
#print axioms SharpMomentGeometry.asymptotic_optimal_total_solid_angle_fraction_limit
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_total_solid_angle_fraction_limit
