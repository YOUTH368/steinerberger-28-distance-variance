/- SPDX-License-Identifier: MIT -/
import ConvexRadiusCentroidMoment
import UnitBallMomentComparison
import ConvexTwoShellVarianceProfileBridge
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Convex global circumradius about the centroid, controlled by the pair-distance variance. -/
theorem closedConvex_radius_variance_of_criterion
    (hd : 0 < Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hK : IsClosed K) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ K, ∀ t : ℝ, 0<t → t<1 →
          VB*((1-t)^Module.finrank ℝ E * t^2 * ‖x-a‖^2) ≤
            VK*((Module.finrank ℝ E:ℝ)/(Module.finrank ℝ E+2)*r^2) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  have hb := convex_isBounded_of_positive_finite_volume K hK.measurableSet hConv hvol hfin
  obtain ⟨R,hR,hCL,hcv,h0,hsub,hLvol,hc,hmap⟩ :=
    closedConvex_normalization_data K hK hConv hb hvol
  let f : E → E := fun x => a + R • x
  let L := f ⁻¹' K
  let v := (unitBallProb : Measure E) L
  let s := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
  have hv0 : v ≠ 0 := (unitBallProb_restrict_normalize L hCL.measurableSet hsub hLvol).1
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top _ _)
  have hs : 0<s := Real.rpow_pos_of_pos hv _
  let B := closedBall a (R*s)
  let B₀ := closedBall (0:E) s
  have hLt : (volume : Measure E) L ≠ ∞ :=
    ((isBounded_closedBall.subset hsub).measure_lt_top).ne
  obtain ⟨hVnorm,hcmp⟩ := centered_starBody_variance_secondMoment_ball_comparison L hCL h0
    (hcv.starConvex h0) hsub hd hLvol hAnalytic hc
  change (volume : Measure E) B₀ = (volume : Measure E) L at hVnorm
  change pairDistanceVariance (normalizedVolume B₀) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume L) ≤
    pairDistanceVariance (normalizedVolume L) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume B₀) at hcmp
  change (normalizedVolume L).map f = normalizedVolume K at hmap
  have hpre : f ⁻¹' B = B₀ := affinity_preimage_closedBall a R s hR
  have hBmap : (normalizedVolume B₀).map f = normalizedVolume B := by
    rw [← hpre]
    exact normalizedVolume_map_affinity B isClosed_closedBall.measurableSet a R hR
  have V1 := volume_affinity_preimage B isClosed_closedBall.measurableSet a R hR
  have V2 := volume_affinity_preimage K hK.measurableSet a R hR
  change (volume : Measure E) (f ⁻¹' B) = _ at V1
  change (volume : Measure E) L = _ at V2
  let w := ENNReal.ofReal ((R ^ Module.finrank ℝ E)⁻¹)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hVBscale : (volume : Measure E) B₀ = w * (volume : Measure E) B := by
    rw [← hpre]
    exact V1
  have hVLscale : (volume : Measure E) L = w * (volume : Measure E) K := V2
  have hVeq : (volume : Measure E) B = (volume : Measure E) K :=
    (ENNReal.mul_right_inj hw0 hwt).1 (hVBscale.symm.trans (hVnorm.trans hVLscale))
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hLvol hLt
  let _ : IsProbabilityMeasure (normalizedVolume B₀) := normalizedVolume_probability B₀
    (measure_closedBall_pos volume (0:E) hs).ne' measure_closedBall_lt_top.ne
  have hVB : pairDistanceVariance (normalizedVolume B) =
      R ^ 2 * pairDistanceVariance (normalizedVolume B₀) := by
    rw [← hBmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume B₀) a R hR
  have hVK : pairDistanceVariance (normalizedVolume K) =
      R ^ 2 * pairDistanceVariance (normalizedVolume L) := by
    rw [← hmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume L) a R hR
  have hMK : (∫ z : E, ‖z-a‖^2 ∂normalizedVolume K) =
      R^2*(∫ z : E, ‖z‖^2 ∂normalizedVolume L) := by
    rw [← hmap, integral_map (by fun_prop : Measurable f).aemeasurable (by fun_prop)]
    change (∫ z : E, ‖a+R • z-a‖^2 ∂normalizedVolume L)=_
    simp_rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow,integral_const_mul]
  have hMB : (∫ z : E, ‖z‖^2 ∂normalizedVolume B₀) =
      (Module.finrank ℝ E:ℝ)/(Module.finrank ℝ E+2)*s^2 := by
    have hh := ConvexDistancePolarProfileRaw.haarUniform_closedBall_dist_sq (0:E) s hs hd
    change (∫ z : E, dist z 0 ^ 2 ∂normalizedVolume B₀) = _ at hh
    simp_rw [dist_zero_right] at hh
    exact hh
  have hVB0 : 0≤pairDistanceVariance (normalizedVolume B) :=
    haarPairDistanceVariance_closedBall_nonneg a (R*s) (mul_pos hR hs)
  refine ⟨R*s,mul_pos hR hs,hVeq,?_⟩
  intro x hx t ht ht1
  have hradius := convex_centroid_radius_moment K hK hConv hvol hfin x hx t ht ht1
  change pairDistanceVariance (normalizedVolume B)*
    ((1-t)^Module.finrank ℝ E*t^2*‖x-a‖^2) ≤
      pairDistanceVariance (normalizedVolume K)*((Module.finrank ℝ E:ℝ)/(Module.finrank ℝ E+2)*(R*s)^2)
  calc
    _ ≤ pairDistanceVariance (normalizedVolume B)*(∫ z : E, ‖z-a‖^2 ∂normalizedVolume K) :=
      mul_le_mul_of_nonneg_left hradius hVB0
    _ ≤ _ := by
      have hscale : ((Module.finrank ℝ E:ℝ)/(Module.finrank ℝ E+2)*(R*s)^2) = R^2*(∫ z : E, ‖z‖^2 ∂normalizedVolume B₀) := by
        rw [hMB]; ring
      rw [hVB,hVK,hMK,hscale]
      nlinarith only [mul_le_mul_of_nonneg_left hcmp (sq_nonneg (R^2))]

/-- General positive finite-volume convex sets, allowing nonclosed sets and
controlling every point of their closure. -/
theorem convex_radius_variance_of_criterion
    (hd : 0 < Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, ∀ t : ℝ, 0<t → t<1 →
          VB*((1-t)^Module.finrank ℝ E * t^2 * ‖x-a‖^2) ≤
            VK*((Module.finrank ℝ E:ℝ)/(Module.finrank ℝ E+2)*r^2) := by
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  obtain ⟨r,hr,hB,hR⟩ := closedConvex_radius_variance_of_criterion hd hAnalytic
    (closure K) isClosed_closure hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin)
  rw [hmap,hV] at hB
  rw [hmap] at hR
  exact ⟨r,hr,hB,hR⟩

#print axioms closedConvex_radius_variance_of_criterion
#print axioms convex_radius_variance_of_criterion
end ConvexDistancePolar
