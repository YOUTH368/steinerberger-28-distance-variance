/- SPDX-License-Identifier: MIT -/
import SharpAffineUnitNormalization
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transport a unit-volume centered compact convex witness to any desired
radius and center while preserving the dimensionless Hausdorff and
variance ratios exactly. -/
theorem affine_centered_unit_witness (L:Set E) (hc:IsCompact L) (hcv:Convex ℝ L)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) L)
    (hcenter:(∫ x:E,x ∂normalizedVolume L)=0)
    (a:E) {r:ℝ} (hr:0<r) :
    let K := (fun x:E=>a+r•x) '' L
    let B := closedBall a r
    IsCompact K ∧ Convex ℝ K ∧
      (volume:Measure E) B=(volume:Measure E) K ∧
      (∫ x:E,x ∂normalizedVolume K)=a ∧
      hausdorffDist K B/r=hausdorffDist L (closedBall (0:E) 1) ∧
      (ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume B))/r^2 =
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
          ConvexDistancePolar.pairDistanceVariance (unitBallProb:Measure E) := by
  dsimp only
  let f : E→E := fun x=>a+r•x
  let K := f '' L
  let B := closedBall a r
  let C := closedBall (0:E) 1
  have hfc : Continuous f := by unfold f; fun_prop
  have hfInj : Function.Injective f := by
    intro x y h
    have hxy := add_left_cancel h
    have hxy' := congrArg (fun z:E=>r⁻¹•z) hxy
    simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using hxy'
  have hfSurj : Function.Surjective f := by
    intro x
    refine ⟨r⁻¹•(x-a),?_⟩
    unfold f
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hLpre : f ⁻¹' K=L := preimage_image_eq _ hfInj
  have hCpre : f ⁻¹' B=C := by
    have h := affinity_preimage_closedBall a r 1 hr
    simpa only [mul_one] using h
  have hImC : f '' C=B := by rw [←hCpre]; exact image_preimage_eq _ hfSurj
  have hcK : IsCompact K := hc.image hfc
  let g : E→ᵃ[ℝ] E :=
    { toFun := f
      linear := r•LinearMap.id
      map_vadd' := by intro p v; unfold f; simp [smul_add,add_comm,add_assoc] }
  have hcvK : Convex ℝ K := hcv.affine_image g
  have hKV : (volume:Measure E) B=(volume:Measure E) K := by
    have h₁ := volume_affinity_preimage B isClosed_closedBall.measurableSet a r hr
    have h₂ := volume_affinity_preimage K hcK.isClosed.measurableSet a r hr
    change (volume:Measure E) (f ⁻¹' B)=_ at h₁
    change (volume:Measure E) (f ⁻¹' K)=_ at h₂
    rw [hCpre] at h₁
    rw [hLpre] at h₂
    have hw0 : ENNReal.ofReal ((r^Module.finrank ℝ E)⁻¹)≠0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne'
    exact (ENNReal.mul_right_inj hw0 ENNReal.ofReal_ne_top).1
      (h₁.symm.trans (hV.trans h₂))
  have hL0 : (volume:Measure E) L≠0 := hV.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hV.symm.trans_ne measure_closedBall_lt_top.ne
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hL0 hLt
  let _ : IsProbabilityMeasure (normalizedVolume C) := normalizedVolume_probability C
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hMap : (normalizedVolume L).map f=normalizedVolume K := by
    rw [←hLpre]
    exact normalizedVolume_map_affinity K hcK.isClosed.measurableSet a r hr
  have hMapB : (normalizedVolume C).map f=normalizedVolume B := by
    rw [←hCpre]
    exact normalizedVolume_map_affinity B isClosed_closedBall.measurableSet a r hr
  have hId := normalizedVolume_integrable_id L hc.isClosed.measurableSet hc.isBounded
  have hfs : Integrable (fun x:E=>r•x) (normalizedVolume L) := hId.smul r
  have hcenterK : (∫ x:E,x ∂normalizedVolume K)=a := by
    calc
      _ = ∫ x:E,x ∂((normalizedVolume L).map f) := by rw [hMap]
      _ = ∫ x:E,(a+r•x) ∂normalizedVolume L :=
        integral_map hfc.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
      _ = _ := by rw [integral_add (integrable_const a) hfs,integral_smul,
        hcenter,smul_zero,add_zero,integral_const,probReal_univ,one_smul]
  have hLn : L.Nonempty := by
    by_contra hn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hCn : C.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  have hH := affine_hausdorffDist_scale a r hr L C hLn hCn hc.isBounded isBounded_closedBall
  change hausdorffDist K (f '' C)=r*hausdorffDist L C at hH
  rw [hImC] at hH
  have hH' : hausdorffDist K B/r=hausdorffDist L C := by rw [hH,mul_comm r,mul_div_cancel_right₀ _ hr.ne']
  have hVK : pairDistanceVariance (normalizedVolume K)=
      r^2*pairDistanceVariance (normalizedVolume L) := by
    rw [←hMap]
    exact pairDistanceVariance_map_affinity (normalizedVolume L) a r hr
  have hVB : pairDistanceVariance (normalizedVolume B)=
      r^2*pairDistanceVariance (normalizedVolume C) := by
    rw [←hMapB]
    exact pairDistanceVariance_map_affinity (normalizedVolume C) a r hr
  refine ⟨hcK,hcvK,hKV,hcenterK,hH',?_⟩
  rw [hVK,hVB]
  change (r^2*pairDistanceVariance (normalizedVolume L)-
    r^2*pairDistanceVariance (normalizedVolume C))/r^2 =
      pairDistanceVariance (normalizedVolume L)-pairDistanceVariance (normalizedVolume C)
  field_simp
end SharpMomentGeometry
#print axioms SharpMomentGeometry.affine_centered_unit_witness
