/- SPDX-License-Identifier: MIT -/
import ConvexCrossMomentActual
import ConvexHausdorffMomentAbsolute
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Equal-volume ball has the smallest radial second moment at its center. -/
theorem normalized_centroid_ball_moment_le (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (a : E) (r : ℝ) (hr : 0<r)
    (hV : (volume : Measure E) (closedBall a r)=(volume : Measure E) K) :
    (∫ z : E, ‖z-a‖^2 ∂normalizedVolume (closedBall a r)) ≤
      (∫ z : E, ‖z-a‖^2 ∂normalizedVolume K) := by
  let B := closedBall a r
  let μ := (volume : Measure E)
  let f : E → ℝ := fun z => dist z a^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall a
  have hiK := ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK a R hR hKfin
  have hiB := ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB a r (Subset.rfl) hBfin
  have h := ConvexDistancePolarProfileRaw.setIntegral_le_of_equal_measure_exchange μ B K hB hK hV hBfin f (r^2)
    hiB hiK (fun z hz => pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz.1) 2)
    (fun z hz => pow_le_pow_left₀ hr.le (lt_of_not_ge (fun hh => hz.2 (mem_closedBall.mpr hh))).le 2)
  simp_rw [←dist_eq_norm]
  change (∫ z : E, dist z a^2 ∂ConvexDistancePolarProfileRaw.haarUniform B) ≤
    (∫ z : E, dist z a^2 ∂ConvexDistancePolarProfileRaw.haarUniform K)
  rw [ConvexDistancePolarProfileRaw.haarUniform_dist_sq_eq_raw,
    ConvexDistancePolarProfileRaw.haarUniform_dist_sq_eq_raw]
  have hν : μ.real K=μ.real B := congrArg ENNReal.toReal hV.symm
  rw [hν]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr measureReal_nonneg)

/-- Moment-weighted cylinder geometry yields a stronger local Hausdorff
stability exponent 2/(d+3) with respect to actual variance excess. -/
theorem closedConvex_variance_hausdorff_moment_of_criterion
    (hd : 0<Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K)
    (hvol : (volume : Measure E) K≠0) (hfin : (volume : Measure E) K≠∞) :
    let a := ∫ z : E, z ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      let H := Metric.hausdorffDist K B
      (volume : Measure E) B=(volume : Measure E) K ∧
        ((VK-VB)^2 < VB^2*((1:ℝ)/64)^(Module.finrank ℝ E+3) →
          VB^2*(H/(32*r))^(Module.finrank ℝ E+3) ≤ (VK-VB)^2) := by
  dsimp only
  let a := ∫ z : E, z ∂normalizedVolume K
  obtain ⟨r,hr,hV,hcmp⟩ := closedConvex_cross_moment_actual_of_criterion hd hAnalytic K hK hcv hvol hfin
  let B := closedBall a r
  let VB := pairDistanceVariance (normalizedVolume B)
  let VK := pairDistanceVariance (normalizedVolume K)
  let H := Metric.hausdorffDist K B
  let mK := ∫ z : E, ‖z-a‖^2 ∂normalizedVolume K
  let mB := ∫ z : E, ‖z-a‖^2 ∂normalizedVolume B
  let G := (mK-mB)/r^2
  let g := (VK-VB)/VB
  let d : ℝ := Module.finrank ℝ E
  have hdR : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast hd
  have hr2 : 0<r^2 := by positivity
  have hMB : mB=d/(d+2)*r^2 := by
    have hh := ConvexDistancePolarProfileRaw.haarUniform_closedBall_dist_sq a r hr hd
    change (∫ z : E, dist z a^2 ∂normalizedVolume B) = _ at hh
    simpa only [dist_eq_norm,mB,d] using hh
  have hVB0 : 0≤VB := haarPairDistanceVariance_closedBall_nonneg a r hr
  have hb := convex_isBounded_of_positive_finite_volume K hK.measurableSet hcv hvol hfin
  have hm := normalized_centroid_ball_moment_le K hK.measurableSet hb a r hr hV
  change mB≤mK at hm
  have hG0 : 0≤G := div_nonneg (sub_nonneg.mpr hm) hr2.le
  have hne : K.Nonempty := by
    by_contra hn
    exact hvol (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  refine ⟨r,hr,hV,?_⟩
  intro hsmall
  change (VK-VB)^2 < VB^2*((1:ℝ)/64)^(Module.finrank ℝ E+3) at hsmall
  have hVB : 0<VB := by
    by_contra! hn
    have hz := le_antisymm hn hVB0
    rw [hz,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul] at hsmall
    exact (not_lt_of_ge (sq_nonneg (VK-0))) hsmall
  have hcmp' : VB*(mK-mB) ≤ (VK-VB)*mB := by
    change VB*mK≤VK*mB at hcmp
    nlinarith only [hcmp]
  have hgG : G ≤ g*(d/(d+2)) := by
    have hMB' : mB/r^2=d/(d+2) := by rw [hMB,mul_div_cancel_right₀ _ hr2.ne']
    rw [←hMB']
    change (mK-mB)/r^2≤((VK-VB)/VB)*(mB/r^2)
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos hVB hr2)).mpr
    rw [←mul_assoc, mul_comm ((mK-mB)/r^2) VB,mul_assoc,div_mul_cancel₀ _ hr2.ne']
    exact hcmp'
  have hg0 : 0≤g := by
    by_contra! hn
    have h : g*(d/(d+2))<0 := mul_neg_of_neg_of_pos hn (div_pos hdR (by linarith))
    exact (not_lt_of_ge (hG0.trans hgG)) h
  have hGg : G≤g := hgG.trans (mul_le_of_le_one_right hg0 ((div_le_one (by linarith : 0<d+2)).mpr (by linarith)))
  have hgsmall : g^2<((1:ℝ)/64)^(Module.finrank ℝ E+3) := by
    change ((VK-VB)/VB)^2<_
    rw [div_pow]
    exact (div_lt_iff₀ (pow_pos hVB 2)).mpr (by rwa [mul_comm])
  have hGsmall := (pow_le_pow_left₀ hG0 hGg 2).trans_lt hgsmall
  have hH := convex_hausdorff_moment_ball_power_le_defect K hK hcv hne hd a r hr hV hGsmall
  have hHg := hH.trans (pow_le_pow_left₀ hG0 hGg 2)
  change VB^2*(H/(32*r))^(Module.finrank ℝ E+3)≤(VK-VB)^2
  calc
    _ ≤ VB^2*g^2 := mul_le_mul_of_nonneg_left hHg (sq_nonneg VB)
    _ = _ := by
      change VB^2*((VK-VB)/VB)^2=_
      rw [div_pow]; field_simp [hVB.ne']

/-- Allow arbitrary positive finite-volume convex sets. -/
theorem convex_variance_hausdorff_moment_of_criterion
    (hd : 0<Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hcv : Convex ℝ K)
    (hvol : (volume : Measure E) K≠0) (hfin : (volume : Measure E) K≠∞) :
    let a := ∫ z : E, z ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      let H := Metric.hausdorffDist (closure K) B
      (volume : Measure E) B=(volume : Measure E) K ∧
        ((VK-VB)^2 < VB^2*((1:ℝ)/64)^(Module.finrank ℝ E+3) →
          VB^2*(H/(32*r))^(Module.finrank ℝ E+3) ≤ (VK-VB)^2) := by
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hcv
  obtain ⟨r,hr,hB,hH⟩ := closedConvex_variance_hausdorff_moment_of_criterion hd hAnalytic
    (closure K) isClosed_closure hcv.closure (hV.trans_ne hvol) (hV.trans_ne hfin)
  rw [hmap,hV] at hB
  rw [hmap] at hH
  exact ⟨r,hr,hB,hH⟩
#print axioms normalized_centroid_ball_moment_le
#print axioms closedConvex_variance_hausdorff_moment_of_criterion
#print axioms convex_variance_hausdorff_moment_of_criterion
end ConvexDistancePolar
