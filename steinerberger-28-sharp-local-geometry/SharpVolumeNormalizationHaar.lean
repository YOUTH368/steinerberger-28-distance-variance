/- SPDX-License-Identifier: MIT -/
import UnitBallConvexVarianceStabilityNarrow
import Mathlib.MeasureTheory.Function.L2Space
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Pointwise

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Subtracting the actual centroid removes precisely its squared norm
from the second moment. -/
theorem secondMoment_about_centroid (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun x : E => x) μ)
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    let a := ∫ x : E, x ∂μ
    (∫ x : E, ‖x-a‖^2 ∂μ) = (∫ x : E, ‖x‖^2 ∂μ)-‖a‖^2 := by
  dsimp only
  let a := ∫ x : E, x ∂μ
  have hinner : Integrable (fun x : E => ⟪x,a⟫) μ := h₁.inner_const a
  have hi : (∫ x : E, ⟪x,a⟫ ∂μ) = ‖a‖^2 := by
    simp_rw [real_inner_comm a _]
    rw [integral_inner h₁ a]
    change ⟪a,a⟫ = ‖a‖^2
    exact real_inner_self_eq_norm_sq _
  change (∫ x : E, ‖x-a‖^2 ∂μ) = (∫ x : E, ‖x‖^2 ∂μ)-‖a‖^2
  simp_rw [norm_sub_sq_real]
  have hsub : Integrable (fun x : E => ‖x‖^2-2*⟪x,a⟫) μ := h₂.sub (hinner.const_mul 2)
  rw [integral_add hsub (integrable_const _)]
  have hinner2 : Integrable (fun x : E => 2*⟪x,a⟫) μ := hinner.const_mul 2
  rw [integral_sub h₂ hinner2, integral_const_mul, hi, integral_const,
    probReal_univ, one_smul]
  ring

/-- Genuine Haar normalization by a positive dilation about the actual centroid.
The left-hand set is the image of K under x ↦ (x-a)/r, expressed as a preimage. -/
theorem affineHaar_secondMoment_exact (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hVol : (volume : Measure E) K ≠ 0)
    (r : ℝ) (hr : 0<r) :
    let a := ∫ x : E, x ∂normalizedVolume K
    let L := (fun x : E => a+r • x) ⁻¹' K
    (∫ x : E, ‖x‖^2 ∂normalizedVolume L) =
      (r^2)⁻¹*((((volume : Measure E).real K)⁻¹ *
        (∫ x : E in K, ‖x‖^2)) - ‖a‖^2) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  let f := fun x : E => a+r • x
  let L := f ⁻¹' K
  let _ : IsProbabilityMeasure (normalizedVolume K) :=
    normalizedVolume_probability K hVol hb.measure_lt_top.ne
  have h₁ := normalizedVolume_integrable_id K hK hb
  have h₂ : Integrable (fun x : E => ‖x‖^2) (normalizedVolume K) := by
    obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
    refine Integrable.of_bound (by fun_prop) (R^2) ?_
    filter_upwards [normalizedVolume_ae_mem K hK] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg x) (by simpa using mem_closedBall.mp (hR hx)) 2
  have hm := secondMoment_about_centroid (normalizedVolume K) h₁ h₂
  change (∫ x : E, ‖x-a‖^2 ∂normalizedVolume K) =
    (∫ x : E, ‖x‖^2 ∂normalizedVolume K)-‖a‖^2 at hm
  have hraw : (∫ x : E, ‖x‖^2 ∂normalizedVolume K) =
      ((volume : Measure E).real K)⁻¹ * (∫ x : E in K, ‖x‖^2) := by
    rw [normalizedVolume, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hraw] at hm
  have hmap : (normalizedVolume L).map f = normalizedVolume K :=
    normalizedVolume_map_affinity K hK a r hr
  have hscale := centered_secondMoment_map_affinity (normalizedVolume L) a r hr
  change (∫ x : E, ‖x-a‖^2 ∂(normalizedVolume L).map f) =
    r^2*(∫ x : E, ‖x‖^2 ∂normalizedVolume L) at hscale
  rw [hmap,hm] at hscale
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume L) = _
  rw [hscale]
  field_simp

/-- Exact Haar moment normalization formula in terms of relative mass excess
and raw moment excess, with the unit ball as reference. -/
theorem actual_haar_moment_normalization (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hVol : (volume : Measure E) K ≠ 0) :
    let d : ℝ := Module.finrank ℝ E
    let q := 1+2/d
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K / V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let g := V⁻¹*(∫ x : E in K, ‖x‖^2) - q⁻¹-v
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    (∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹ =
      (1+v)^(-q)*(q⁻¹+v+g) - (1+v)^(1-q)*‖a‖^2-q⁻¹ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let q := 1+2/d
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K / V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let g := V⁻¹*(∫ x : E in K, ‖x‖^2)-q⁻¹-v
  let r := (1+v)^(1/d)
  let L := (fun x : E => a+r • x) ⁻¹' K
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
  have h := affineHaar_secondMoment_exact K hK hb hVol r hr
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume L) =
    (r^2)⁻¹*( ((volume : Measure E).real K)⁻¹ *
      (∫ x : E in K, ‖x‖^2) - ‖a‖^2) at h
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume L)-q⁻¹ =
    (1+v)^(-q)*(q⁻¹+v+g) - (1+v)^(1-q)*‖a‖^2-q⁻¹
  rw [h]
  have hrpow : (r^2)⁻¹ = (1+v)^(1-q:ℝ) := by
    unfold r q
    rw [← Real.rpow_natCast r 2] 
    change (((1+v)^(1/d:ℝ))^(2:ℝ))⁻¹ = _
    rw [← Real.rpow_mul hvp.le, ← Real.rpow_neg hvp.le]
    congr 1
    ring
  have hqp : q≠0 := by unfold q; positivity
  have hraw : ((volume : Measure E).real K)⁻¹ * (∫ x : E in K, ‖x‖^2) =
    (q⁻¹+v+g)/(1+v) := by
    unfold g
    rw [hv]
    field_simp
    ring
  rw [hrpow,hraw]
  have hp : (1+v)^(1-q:ℝ) = (1+v)^(-q:ℝ)*(1+v) := by
    calc
      _ = (1+v)^(-q+1:ℝ) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hvp, Real.rpow_one]
  rw [hp]
  have hh : (1+v)*((q⁻¹+v+g)/(1+v)) = q⁻¹+v+g := by
    field_simp [hvp.ne']
  rw [mul_assoc _ (1+v), mul_sub, hh]
  ring

#print axioms secondMoment_about_centroid
#print axioms affineHaar_secondMoment_exact
#print axioms actual_haar_moment_normalization
end ConvexDistancePolar
