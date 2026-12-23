/- SPDX-License-Identifier: MIT -/
import PlanarNormalizedStarBodyUpperHalfMoment
import PlanarNormalizedStarBodyImprovedMoment
import ConvexTwoShellVarianceProfileBridge
import DimTwoActualPotentialFinalNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The upper-half two-bin angular moment bound yields the stronger
cross-multiplied variance bound for closed positive-volume convex bodies. -/
theorem closedConvex_planar_variance_angular_profile
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hK : IsClosed K) (hConv : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hvol : (volume : Measure E) K ≠ 0) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        δ < 1 ∧
        (VarianceCut.pairDistanceVariance (normalizedVolume B) * (4*δ^2) ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B)) ∧
        ((1/2:ℝ) ≤ δ →
          VarianceCut.pairDistanceVariance (normalizedVolume B) * δ ≤
          (1-δ)*(VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B))) := by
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
    rw [hd]
    exact Real.rpow_le_one hv.le hv1 (by norm_num)
  let B := closedBall a (R*t)
  let B₀ := closedBall (0:E) t
  have hLt : (volume : Measure E) L ≠ ∞ :=
    ((isBounded_closedBall.subset hsub).measure_lt_top).ne
  obtain ⟨hVnorm,hcmp⟩ := centered_starBody_variance_secondMoment_ball_comparison L hCL h0
    (hcv.starConvex h0) hsub (by omega) hLvol (actual_finrank_two_unitBall_comparison hd) hc
  change (volume : Measure E) B₀ = (volume : Measure E) L at hVnorm
  change pairDistanceVariance (normalizedVolume B₀) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume L) ≤
    pairDistanceVariance (normalizedVolume L) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume B₀) at hcmp
  let δ₀ := (volume : Measure E).real (B₀ \ L) / (volume : Measure E).real B₀
  have hMB : 0 < ∫ x : E, ‖x‖^2 ∂normalizedVolume B₀ := by
    have hh := ConvexDistancePolarProfileRaw.haarUniform_closedBall_dist_sq
      (0:E) t ht (by omega : 0 < Module.finrank ℝ E)
    change (∫ x : E, dist x 0 ^ 2 ∂normalizedVolume B₀) = _ at hh
    simp_rw [dist_zero_right] at hh
    rw [hh,hd]
    positivity
  have hVB₀ : 0 ≤ pairDistanceVariance (normalizedVolume B₀) :=
    haarPairDistanceVariance_closedBall_nonneg (0:E) t ht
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
  have hν₀ : 0 < (volume : Measure E).real B₀ :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) ht).ne' measure_closedBall_lt_top.ne
  have hδ₀1 : δ₀ ≤ 1 := (div_le_one hν₀).mpr (measureReal_mono sdiff_subset measure_closedBall_lt_top.ne)
  have hδ₀lt : δ₀ < 1 := by
    by_contra! hn
    have heq : δ₀ = 1 := le_antisymm hδ₀1 hn
    have hhalf₀ : (1/2:ℝ) ≤ δ₀ := by rw [heq]; norm_num
    have hm := planar_normalized_starBody_secondMoment_deficit_upper_half hd L hCL h0
      (hcv.starConvex h0) hsub hLvol t ht ht1 hVnorm hhalf₀
    change (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) * δ₀ ≤
      (1-δ₀)*((∫ x : E, ‖x‖^2 ∂normalizedVolume L) -
        (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀)) at hm
    rw [heq] at hm
    norm_num at hm
    exact (not_le_of_gt hMB) hm
  have hm4 := planar_normalized_starBody_secondMoment_deficit_four hd L hCL h0
    (hcv.starConvex h0) hsub hLvol t ht ht1 hVnorm
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) * (4*δ₀^2) ≤
    (∫ x : E, ‖x‖^2 ∂normalizedVolume L) -
      (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) at hm4
  have hgap4 := variance_profile_gap_of_cross_moment hMB hVB₀ hcmp hm4
  refine ⟨R*t,mul_pos hR ht,hVeq,?_,?_,?_⟩
  · change δ < 1
    rw [← hδ]
    exact hδ₀lt
  · change pairDistanceVariance (normalizedVolume B)*(4*δ^2) ≤
      pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B)
    rw [hVB,hVK,← hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hgap4 (sq_nonneg R)]
  · intro hhalf
    change (1/2:ℝ) ≤ δ at hhalf
    have hhalf₀ : (1/2:ℝ) ≤ δ₀ := by rw [hδ]; exact hhalf
    have hm := planar_normalized_starBody_secondMoment_deficit_upper_half hd L hCL h0
      (hcv.starConvex h0) hsub hLvol t ht ht1 hVnorm hhalf₀
    change (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀) * δ₀ ≤
      (1-δ₀)*((∫ x : E, ‖x‖^2 ∂normalizedVolume L) -
        (∫ x : E, ‖x‖^2 ∂normalizedVolume B₀)) at hm
    have hgap₀ : pairDistanceVariance (normalizedVolume B₀) * δ₀ ≤
        (1-δ₀)*(pairDistanceVariance (normalizedVolume L)-
          pairDistanceVariance (normalizedVolume B₀)) := by
      apply (mul_le_mul_iff_left₀ hMB).mp
      nlinarith only [mul_le_mul_of_nonneg_left hm hVB₀,
        mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr hδ₀1)]
    change pairDistanceVariance (normalizedVolume B)*δ ≤
      (1-δ)*(pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B))
    rw [hVB,hVK,← hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hgap₀ (sq_nonneg R)]

/-- Native actual planar convex variance stability with the exact
upper-half angular profile bound δ/(1−δ) in cross-multiplied form.
No extra measurability, centroid, or analytic assumptions remain. -/
theorem actual_finrank_two_variance_angular_profile
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        δ < 1 ∧
        (VarianceCut.pairDistanceVariance (normalizedVolume B) * (4*δ^2) ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B)) ∧
        ((1/2:ℝ) ≤ δ →
          VarianceCut.pairDistanceVariance (normalizedVolume B) * δ ≤
          (1-δ)*(VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B))) := by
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
  obtain ⟨r,hr,hBall,hGap⟩ := closedConvex_planar_variance_angular_profile hd
    (closure K) isClosed_closure hConv.closure hb (hV.trans_ne hvol)
  rw [hmap,hV] at hBall
  rw [hmap,hdiff] at hGap
  exact ⟨r,hr,hBall,hGap⟩

/-- Complete two-bin angular lower profile in dimension two. -/
def planarAngularProfile (δ : ℝ) : ℝ :=
  if δ ≤ (1/2:ℝ) then 4*δ^2 else δ/(1-δ)

theorem actual_finrank_two_variance_piecewise_angular_deficit
    (hd : Module.finrank ℝ E = 2)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        δ < 1 ∧
        VarianceCut.pairDistanceVariance (normalizedVolume B) * planarAngularProfile δ ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hδlt,h4,hU⟩ := actual_finrank_two_variance_angular_profile hd K hConv hvol hfin
  let B := closedBall a r
  let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
  change δ < 1 at hδlt
  refine ⟨r,hr,hV,hδlt,?_⟩
  change VarianceCut.pairDistanceVariance (normalizedVolume B) * planarAngularProfile δ ≤ _
  unfold planarAngularProfile
  split_ifs with hh
  · exact h4
  · have h := hU (le_of_not_ge hh)
    change VarianceCut.pairDistanceVariance (normalizedVolume B) * δ ≤
      (1-δ)*(VarianceCut.pairDistanceVariance (normalizedVolume K) -
        VarianceCut.pairDistanceVariance (normalizedVolume B)) at h
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr hδlt)).mpr
    simpa only [mul_comm (1-δ)] using h

#print axioms closedConvex_planar_variance_angular_profile
#print axioms actual_finrank_two_variance_angular_profile
#print axioms actual_finrank_two_variance_piecewise_angular_deficit
end ConvexDistancePolar
