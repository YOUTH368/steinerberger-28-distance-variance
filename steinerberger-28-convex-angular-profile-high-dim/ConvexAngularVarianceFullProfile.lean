/- SPDX-License-Identifier: MIT -/
import StarBodyNormalizedAngularProfileAllDim
import ConvexTwoShellVarianceProfileBridge

set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unified angular quadratic and tail-profile stability under the actual unit-ball comparison criterion. -/
theorem closedConvex_variance_deficit_angularProfile_of_criterion
    (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hK : IsClosed K) (hConv : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hvol : (volume : Measure E) K ≠ 0) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        pairDistanceVariance (normalizedVolume B) * (angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ) ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨R,hR,hCL,hcv,h0,hsub,hLvol,hc,hmap⟩ :=
    closedConvex_normalization_data K hK hConv hb hvol
  let f : E → E := fun x => a + R • x
  let L := f ⁻¹' K
  let η := (unitBallProb : Measure E)
  let v := η L
  let t := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
  have hv0 : v ≠ 0 := (unitBallProb_restrict_normalize L hCL.measurableSet hsub hLvol).1
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η L)
  have hv1 : v.toReal ≤ 1 := by
    have h : v ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
  have ht : 0 < t := Real.rpow_pos_of_pos hv _
  have ht1 : t ≤ 1 := by
    change v.toReal^(1/(Module.finrank ℝ E:ℝ)) ≤ 1
    exact Real.rpow_le_one hv.le hv1 (by positivity)
  let B := closedBall a (R*t)
  let B₀ := closedBall (0:E) t
  have hLt : (volume : Measure E) L ≠ ∞ :=
    ((isBounded_closedBall.subset hsub).measure_lt_top).ne
  obtain ⟨hVnorm,hcmp⟩ := centered_starBody_variance_secondMoment_ball_comparison L hCL h0
    (hcv.starConvex h0) hsub (by omega) hLvol hAnalytic hc
  change (volume : Measure E) B₀ = (volume : Measure E) L at hVnorm
  change pairDistanceVariance (normalizedVolume B₀) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume L) ≤
    pairDistanceVariance (normalizedVolume L) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume B₀) at hcmp
  let δ₀ := (volume : Measure E).real (B₀ \ L) / (volume : Measure E).real B₀
  obtain ⟨hδlt,hm⟩ := normalized_starBody_secondMoment_angularProfile_allDim hd L hCL h0
    (hcv.starConvex h0) hsub hLvol t ht ht1 hVnorm
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) * (angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ₀) ≤
    (∫ x : E, ‖x‖^2 ∂normalizedVolume L) -
      (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) at hm
  have hMB : 0 < ∫ x : E, ‖x‖^2 ∂normalizedVolume B₀ := by
    have hh := ConvexDistancePolarProfileRaw.haarUniform_closedBall_dist_sq
      (0:E) t ht (by omega : 0 < Module.finrank ℝ E)
    change (∫ x : E, dist x 0 ^ 2 ∂normalizedVolume B₀) = _ at hh
    simp_rw [dist_zero_right] at hh
    rw [hh]
    positivity
  have hVB₀ : 0 ≤ pairDistanceVariance (normalizedVolume B₀) :=
    haarPairDistanceVariance_closedBall_nonneg (0:E) t ht
  have hgap₀ := variance_profile_gap_of_cross_moment hMB hVB₀ hcmp hm
  change (normalizedVolume L).map f = normalizedVolume K at hmap
  have hpre : f ⁻¹' B = B₀ := affinity_preimage_closedBall a R t hR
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
  have hwR : 0 < w.toReal := ENNReal.toReal_pos hw0 hwt
  have hVBscale : (volume : Measure E) B₀ = w * (volume : Measure E) B := by
    rw [← hpre]
    exact V1
  have hVLscale : (volume : Measure E) L = w * (volume : Measure E) K := V2
  have hVeq : (volume : Measure E) B = (volume : Measure E) K :=
    (ENNReal.mul_right_inj hw0 hwt).1 (hVBscale.symm.trans (hVnorm.trans hVLscale))
  have hpreDiff : f ⁻¹' (B \ K) = B₀ \ L := by
    rw [preimage_sdiff,hpre]
  have hVDscale := volume_affinity_preimage (B \ K)
    (isClosed_closedBall.measurableSet.diff hK.measurableSet) a R hR
  change (volume : Measure E) (f ⁻¹' (B \ K)) = _ at hVDscale
  rw [hpreDiff] at hVDscale
  let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
  have hδ : δ₀ = δ := by
    change ((volume : Measure E) (B₀ \ L)).toReal / ((volume : Measure E) B₀).toReal =
      ((volume : Measure E) (B \ K)).toReal / ((volume : Measure E) B).toReal
      
    rw [hVDscale,hVBscale,ENNReal.toReal_mul,ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hwR.ne'
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hLvol hLt
  let _ : IsProbabilityMeasure (normalizedVolume B₀) := normalizedVolume_probability B₀
    (measure_closedBall_pos volume (0:E) ht).ne' measure_closedBall_lt_top.ne
  have hVB : pairDistanceVariance (normalizedVolume B) =
      R ^ 2 * pairDistanceVariance (normalizedVolume B₀) := by
    rw [← hBmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume B₀) a R hR
  have hVK : pairDistanceVariance (normalizedVolume K) =
      R ^ 2 * pairDistanceVariance (normalizedVolume L) := by
    rw [← hmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume L) a R hR
  refine ⟨R*t,mul_pos hR ht,hVeq,by change δ < 1; rw [← hδ]; exact hδlt,?_⟩
  change pairDistanceVariance (normalizedVolume B)* (angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ) ≤
    pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B)
  rw [hVB,hVK,← hδ]
  nlinarith only [mul_le_mul_of_nonneg_left hgap₀ (sq_nonneg R)]

/-- Arbitrary positive finite-volume convex sets, modulo the unit-ball comparison criterion. -/
theorem convex_variance_deficit_angularProfile_of_criterion
    (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        pairDistanceVariance (normalizedVolume B) * (angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ) ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  have hae : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hConv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hdiff (S : Set E) : (volume : Measure E).real (S \ closure K) =
      (volume : Measure E).real (S \ K) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    exact congrArg (fun p : Prop => x ∈ S ∧ ¬p) hx
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  have hb := convex_isBounded_of_positive_finite_volume (closure K)
    isClosed_closure.measurableSet hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin)
  obtain ⟨r,hr,hBall,hGap⟩ := closedConvex_variance_deficit_angularProfile_of_criterion hd hAnalytic
    (closure K) isClosed_closure hConv.closure hb (hV.trans_ne hvol)
  rw [hmap,hV] at hBall
  rw [hmap,hdiff] at hGap
  exact ⟨r,hr,hBall,hGap⟩

#print axioms closedConvex_variance_deficit_angularProfile_of_criterion
#print axioms convex_variance_deficit_angularProfile_of_criterion
end ConvexDistancePolar
