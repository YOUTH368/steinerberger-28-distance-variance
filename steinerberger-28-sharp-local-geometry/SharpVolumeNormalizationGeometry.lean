/- SPDX-License-Identifier: MIT -/
import SharpVolumeNormalizationActualError
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual affine preimage under the inverse of recentering and positive
dilation is bounded, measurable, has positive finite volume and centroid zero. -/
theorem affineHaar_centroid_zero (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hVol : (volume : Measure E) K ≠ 0)
    (r : ℝ) (hr : 0<r) :
    let a := ∫ x : E, x ∂normalizedVolume K
    let L := (fun x : E => a+r • x) ⁻¹' K
    MeasurableSet L ∧ Bornology.IsBounded L ∧ (volume : Measure E) L ≠ 0 ∧
      (∫ x : E, x ∂normalizedVolume L) = 0 := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  let f := fun x : E => a+r • x
  let L := f ⁻¹' K
  have hfC : Continuous f := continuous_const.add (continuous_const.smul continuous_id)
  have hLm : MeasurableSet L := hK.preimage hfC.measurable
  obtain ⟨R,hR⟩ := hb.subset_closedBall a
  have hpre := affinity_preimage_closedBall a r (R/r) hr
  rw [show r*(R/r)=R by field_simp] at hpre
  have hLb : Bornology.IsBounded L := isBounded_closedBall.subset (by
    rw [← hpre]; exact preimage_mono hR)
  have hLv : (volume : Measure E) L ≠ 0 := by
    change (volume : Measure E) (f ⁻¹' K) ≠ 0
    rw [volume_affinity_preimage K hK a r hr]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne' hVol
  let _ : IsProbabilityMeasure (normalizedVolume L) :=
    normalizedVolume_probability L hLv hLb.measure_lt_top.ne
  have hmap : (normalizedVolume L).map f = normalizedVolume K :=
    normalizedVolume_map_affinity K hK a r hr
  have hfi := normalizedVolume_integrable_id L hLm hLb
  have hfs : Integrable (fun x : E => r • x) (normalizedVolume L) := Integrable.smul r hfi
  have hc : (∫ x : E, x ∂normalizedVolume L) = 0 := by
    have hh : a = a + r • (∫ x : E, x ∂normalizedVolume L) := calc
      a = ∫ x : E, x ∂((normalizedVolume L).map f) := by rw [hmap]
      _ = ∫ x : E, (a + r • x) ∂normalizedVolume L :=
        integral_map hfC.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
      _ = _ := by
        rw [integral_add (integrable_const a) hfs, integral_smul,
          integral_const, probReal_univ, one_smul]
    have hz : r • (∫ x : E, x ∂normalizedVolume L) = 0 :=
      add_left_cancel (hh.symm.trans (add_zero a).symm)
    exact (smul_eq_zero.mp hz).resolve_left hr.ne'
  exact ⟨hLm,hLb,hLv,hc⟩

/-- The volume correcting exponent yields a genuine equal-volume centered
Haar competitor, not just a scalar proxy. -/
theorem actual_haar_equalVolume_centered (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K ≠ 0) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    0 < r ∧ MeasurableSet L ∧ Bornology.IsBounded L ∧
      (volume : Measure E) L = (volume : Measure E) B ∧
      (∫ x : E, x ∂normalizedVolume L) = 0 := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let r := (1+v)^(1/d)
  let f := fun x : E => a+r • x
  let L := f ⁻¹' K
  have hd' : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
    measure_closedBall_lt_top.ne
  have hKpos : 0<(volume : Measure E).real K :=
    ENNReal.toReal_pos hVol hb.measure_lt_top.ne
  have hv : 1+v = (volume : Measure E).real K / V := by unfold v; ring
  have hvp : 0<1+v := by rw [hv]; exact div_pos hKpos hV
  have hr : 0<r := Real.rpow_pos_of_pos hvp _
  obtain ⟨hLm,hLb,_,hc⟩ := affineHaar_centroid_zero K hK hb hVol r hr
  have hpow : r^(Module.finrank ℝ E) = 1+v := by
    change ((1+v)^(1/d:ℝ))^(Module.finrank ℝ E) = _
    rw [← Real.rpow_mul_natCast hvp.le]
    have he : (1/d)*(Module.finrank ℝ E:ℝ) = 1 := by
      change 1/d*d=1
      field_simp
    rw [he, Real.rpow_one]
  have hLeq : (volume : Measure E) L = (volume : Measure E) B := by
    apply (ENNReal.toReal_eq_toReal_iff'
      hLb.measure_lt_top.ne measure_closedBall_lt_top.ne).mp
    change ((volume : Measure E) (f ⁻¹' K)).toReal = V
    rw [volume_affinity_preimage K hK a r hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _)),hpow,hv]
    change (((volume : Measure E).real K /V)⁻¹)*(volume : Measure E).real K = V
    field_simp
  exact ⟨hr,hLm,hLb,hLeq,hc⟩

/-- The normalized unit-ball moment is exactly (1+2/d)⁻¹. -/
theorem actual_unitBall_moment (hd : 2 ≤ Module.finrank ℝ E) :
    let d : ℝ := Module.finrank ℝ E
    let q := 1+2/d
    let B := closedBall (0:E) 1
    (∫ x : E, ‖x‖^2 ∂normalizedVolume B) = q⁻¹ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let q := 1+2/d
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  have hd' : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
    measure_closedBall_lt_top.ne
  have hq : q⁻¹ = d/(d+2) := by
    unfold q
    field_simp
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume B) = q⁻¹
  rw [normalizedVolume, integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change V⁻¹*(∫ x : E in B, ‖x‖^2) = _
  have hI := integral_norm_sq_closedBall_center_zero (E:=E) 1 (by norm_num) (by omega)
  change (∫ x : E in B, ‖x‖^2) = d/(d+2)*V*1^2 at hI
  rw [hI,hq]
  field_simp

/-- Raw defect expressed as the signed weighted integral difference on K and B,
equal to the scalar quantity from the exact geometric normalization. -/
theorem actual_haar_raw_weighted_defect
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K) :
    let d : ℝ := Module.finrank ℝ E
    let q := 1+2/d
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K/V-1
    let g := V⁻¹*(∫ x : E in K, ‖x‖^2)-q⁻¹-v
    g = V⁻¹*((∫ x : E in K, ‖x‖^2-1) - (∫ x : E in B, ‖x‖^2-1)) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let q := 1+2/d
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K/V-1
  have hd' : 0<d := by
    change 0<(Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
    measure_closedBall_lt_top.ne
  have hq : q⁻¹ = d/(d+2) := by
    unfold q
    field_simp
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hKI : Integrable (fun x : E => ‖x‖^2) ((volume : Measure E).restrict K) := by
    change IntegrableOn (fun x : E => ‖x‖^2) K volume
    simpa only [dist_zero_right] using
      integrableOn_dist_sq_of_subset_closedBall K hK 0 R hR
        hb.measure_lt_top.ne
  have hBI : Integrable (fun x : E => ‖x‖^2) ((volume : Measure E).restrict B) := by
    change IntegrableOn (fun x : E => ‖x‖^2) B volume
    simpa only [dist_zero_right] using
      integrableOn_dist_sq_of_subset_closedBall B
        isClosed_closedBall.measurableSet 0 1 Subset.rfl measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure ((volume : Measure E).restrict K) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let _ : IsFiniteMeasure ((volume : Measure E).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hI := integral_norm_sq_closedBall_center_zero (E:=E) 1 (by norm_num) (by omega)
  change (∫ x : E in B, ‖x‖^2) = d/(d+2)*V*1^2 at hI
  change V⁻¹*(∫ x : E in K, ‖x‖^2)-q⁻¹-v =
    V⁻¹*((∫ x : E in K, ‖x‖^2-1)-(∫ x : E in B, ‖x‖^2-1))
  rw [integral_sub hKI (integrable_const _), integral_sub hBI (integrable_const _),
    setIntegral_const, setIntegral_const, smul_eq_mul,mul_one,smul_eq_mul,mul_one,
    hI,hq]
  unfold v
  field_simp
  ring

#print axioms affineHaar_centroid_zero
#print axioms actual_haar_equalVolume_centered
#print axioms actual_unitBall_moment
#print axioms actual_haar_raw_weighted_defect
end ConvexDistancePolar
