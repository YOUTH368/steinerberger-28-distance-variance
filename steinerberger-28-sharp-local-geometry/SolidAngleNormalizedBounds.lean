/- SPDX-License-Identifier: MIT -/
import SolidAngleVolumeBounds
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual solid-angle sector volume divided by the transverse scaling
and unit-ball Haar volume. This is a dimensionless volume ratio, not a
sphere area assertion. -/
def normalizedNegativeRayConeVolume (C:Set E) (e:E) (h τ:ℝ) : ℝ :=
  (volume:Measure E).real (actualNegativeRayCone C e h τ) /
    ((Real.sqrt h)^Module.finrank ℝ ((ℝ∙e)ᗮ) *
      (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1))

/-- Remove the common square-root scaling from a slope. -/
def reducedRaySlope (h r:ℝ) : ℝ := r/Real.sqrt (1-h*r^2)

theorem raySlopeRadius_factor (h r:ℝ) :
    raySlopeRadius h r=Real.sqrt h*reducedRaySlope h r := by
  unfold raySlopeRadius reducedRaySlope
  rw [mul_div_assoc]

/-- Exact normalized lower and upper bounds, with the common h scaling
canceled but no limit passage yet. -/
theorem normalizedNegativeRayConeVolume_bounds (C:Set E) (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E)
    {h τ ai bi ao bo:ℝ} (hh:0<h)
    (hai:0≤ai) (habi:ai≤bi) (hbi:h*bi^2<1)
    (hao:0≤ao) (habo:ao≤bo) (hbo:h*bo^2<1)
    (hin:radialAnnulus ai bi⊆projectedNegativeRadialSet C e he h τ)
    (hout:projectedNegativeRadialSet C e he h τ⊆radialAnnulus ao bo) :
    let m := Module.finrank ℝ ((ℝ∙e)ᗮ)
    let L := Real.sqrt (1-h*bi^2)
    (L^(m+1)/(m+1))*(reducedRaySlope h bi^m-reducedRaySlope h ai^m)≤
      normalizedNegativeRayConeVolume C e h τ ∧
    normalizedNegativeRayConeVolume C e h τ≤
      (1/(m+1))*(reducedRaySlope h bo^m-reducedRaySlope h ao^m) := by
  dsimp only
  let m := Module.finrank ℝ ((ℝ∙e)ᗮ)
  let w := (volume:Measure ((ℝ∙e)ᗮ)).real (closedBall 0 1)
  let L := Real.sqrt (1-h*bi^2)
  let V := (volume:Measure E).real (actualNegativeRayCone C e h τ)
  let hscale := (Real.sqrt h)^m*w
  have hw : 0<w := ENNReal.toReal_pos (measure_closedBall_pos volume (0:((ℝ∙e)ᗮ)) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hs : 0<hscale := mul_pos (pow_pos (Real.sqrt_pos.2 hh) _) hw
  have hfin : (volume:Measure E) (actualNegativeRayCone C e h τ)≠∞ := by
    have hsub : actualNegativeRayCone C e h τ⊆closedBall (0:E) 1 := fun x hx=>hx.1
    exact measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne
  have hBounds := actualNegativeRayCone_volume_sandwich C e he hd hh hai habi hbi hao habo hbo hin hout
  have hNlo : 0≤L^(m+1)/(m+1)*(raySlopeRadius h bi^m-raySlopeRadius h ai^m)*w := by
    apply mul_nonneg _ hw.le
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (raySlopeRadius_nonneg hai) (raySlopeRadius_mono hh hai habi hbi) _)
  have hNhi : 0≤1/(m+1)*(raySlopeRadius h bo^m-raySlopeRadius h ao^m)*w := by
    apply mul_nonneg _ hw.le
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (raySlopeRadius_nonneg hao) (raySlopeRadius_mono hh hao habo hbo) _)
  have hlo := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hBounds.1
  have hhi := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 hBounds.2
  change (ENNReal.ofReal (L^(m+1)/(m+1)*(raySlopeRadius h bi^m-raySlopeRadius h ai^m)*w)).toReal≤V at hlo
  change V≤(ENNReal.ofReal (1/(m+1)*(raySlopeRadius h bo^m-raySlopeRadius h ao^m)*w)).toReal at hhi
  rw [ENNReal.toReal_ofReal hNlo] at hlo
  rw [ENNReal.toReal_ofReal hNhi] at hhi
  change _≤V/hscale ∧ V/hscale≤_
  constructor
  · apply (le_div_iff₀ hs).2
    calc
      _ = L^(m+1)/(m+1)*(raySlopeRadius h bi^m-raySlopeRadius h ai^m)*w := by
        unfold hscale
        simp_rw [raySlopeRadius_factor,mul_pow]
        ring
      _ ≤ V := hlo
  · apply (div_le_iff₀ hs).2
    calc
      V ≤ 1/(m+1)*(raySlopeRadius h bo^m-raySlopeRadius h ao^m)*w := hhi
      _ = _ := by
        unfold hscale
        simp_rw [raySlopeRadius_factor,mul_pow]
        ring

end SharpMomentGeometry
#print axioms SharpMomentGeometry.raySlopeRadius_factor
#print axioms SharpMomentGeometry.normalizedNegativeRayConeVolume_bounds
