/- SPDX-License-Identifier: MIT -/
import SharpPolarRadialIntegral
import SharpBallPotentialDerivative
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine Haar polar representation, with the point zero omitted
only as a Haar-null singleton. -/
theorem haar_integral_polar_full (hd : 0<Module.finrank ℝ E) (F : E→ℝ) :
    let μ := (volume : Measure E)
    (∫ x : E,F x ∂μ) =
      ∫ z : sphere (0:E) 1 × Ioi (0:ℝ), F ((z.2:ℝ) • (z.1:E))
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by
  dsimp only
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let μ := (volume : Measure E)
  let L := homeomorphUnitSphereProd E
  let g := fun z : sphere (0:E) 1 × Ioi (0:ℝ) => F ((L.symm z : ({(0:E)}ᶜ : Set E)):E)
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), F (x:E) ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton]
    _ = ∫ z : sphere (0:E) 1 × Ioi (0:ℝ),g z
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1)) := by
      have hh := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) g
      simpa only [g,L,Homeomorph.symm_apply_apply] using hh
    _ = _ := by
      simp only [g,L,homeomorphUnitSphereProd_symm_apply_coe]
      rfl

theorem haar_integrable_polar_full (hd : 0<Module.finrank ℝ E) (F : E→ℝ)
    (hF : Integrable F (volume : Measure E)) :
    let μ := (volume : Measure E)
    Integrable (fun z : sphere (0:E) 1 × Ioi (0:ℝ) => F ((z.2:ℝ) • (z.1:E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  dsimp only
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let μ := (volume : Measure E)
  let L := homeomorphUnitSphereProd E
  let g := fun z : sphere (0:E) 1 × Ioi (0:ℝ) => F ((L.symm z : ({(0:E)}ᶜ : Set E)):E)
  have hsub := (integrableOn_iff_comap_subtypeVal (s:=({(0:E)}ᶜ : Set E))
      (measurableSet_singleton _).compl).mp (hF.integrableOn)
  have hh : Integrable (g ∘ L) (μ.comap Subtype.val) := by
    simpa only [Function.comp_def,g,L,Homeomorph.symm_apply_apply] using hsub
  have hprod := (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _) (g:=g)).mp hh
  simpa only [g,L,homeomorphUnitSphereProd_symm_apply_coe] using hprod

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The tangent unit ball at e, represented in radial coordinates, has
outer ray length 2⟪u,e⟫ whenever this is positive. -/
theorem tangentBall_mem_ray_iff (e u : E) (he : ‖e‖=1) (hu : ‖u‖=1)
    {r : ℝ} (hr : 0<r) :
    r • u ∈ closedBall e 1 ↔ r≤2*⟪u,e⟫ := by
  rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
    real_inner_smul_left,he,one_pow]
  constructor
  · intro h
    have hh : r*(r-2*⟪u,e⟫)≤0 := by nlinarith only [h]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh hr)
  · intro h
    have hh : r*(r-2*⟪u,e⟫)≤0 := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h)
    nlinarith only [hh]

/-- Exact unnormalized tangent-ball identity between its radial first
moment and the projection of its direction onto e. -/
theorem tangentBall_direction_moment_identity (hd : 2≤Module.finrank ℝ E)
    (e : E) (he : ‖e‖=1) :
    let d : ℝ := Module.finrank ℝ E
    (∫ x : E in closedBall e 1, ⟪x,e⟫/‖x‖) =
      ((d+1)/(2*d))*(∫ x : E in closedBall e 1, ‖x‖) := by
  dsimp only
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0<Module.finrank ℝ E)
  let D := Module.finrank ℝ E
  let d : ℝ := D
  let n := D-1
  let μ := (volume : Measure E)
  let T := closedBall e 1
  let F := T.indicator (fun x : E => ⟪x,e⟫/‖x‖)
  let G := T.indicator (fun x : E => ‖x‖)
  let σ := μ.toSphere
  let ν := Measure.volumeIoiPow n
  let fg := fun z : sphere (0:E) 1 × Ioi (0:ℝ) =>
    if (z.2:ℝ)≤2*⟪(z.1:E),e⟫ then ⟪(z.1:E),e⟫ else 0
  let gg := fun z : sphere (0:E) 1 × Ioi (0:ℝ) =>
    if (z.2:ℝ)≤2*⟪(z.1:E),e⟫ then (z.2:ℝ) else 0
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet
  have hd' : 0<D := by omega
  have hdR : 0<d := by
    change 0<(D:ℝ)
    exact_mod_cast hd'
  have hD1 : n+1=D := by omega
  have hD2 : n+1+1=D+1 := by omega
  have hFint : Integrable F μ := by
    apply (integrable_indicator_iff hT).2
    let _ : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have hm : Measurable (fun x : E => ⟪x,e⟫/‖x‖) := by fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (norm_nonneg _)]
    by_cases hx : x=0
    · simp [hx]
    · apply (div_le_one (norm_pos_iff.mpr hx)).mpr
      simpa only [he,mul_one] using abs_real_inner_le_norm x e
  have hGint : Integrable G μ := by
    apply (integrable_indicator_iff hT).2
    let _ : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    apply Integrable.of_bound (by fun_prop) 2
    filter_upwards [ae_restrict_mem hT] with x hx
    have hxn : ‖x-e‖≤1 := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    have hh : ‖x‖≤‖x-e‖+‖e‖ := by simpa only [sub_add_cancel] using norm_add_le (x-e) e
    linarith
  have hfg (z : sphere (0:E) 1 × Ioi (0:ℝ)) : F ((z.2:ℝ) • (z.1:E))=fg z := by
    have hu : ‖(z.1:E)‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp z.1.property
    have hr : 0<(z.2:ℝ) := z.2.property
    have hmem := tangentBall_mem_ray_iff e (z.1:E) he hu hr
    by_cases h : (z.2:ℝ)≤2*⟪(z.1:E),e⟫
    · rw [show F ((z.2:ℝ) • (z.1:E)) =
          ⟪(z.2:ℝ) • (z.1:E),e⟫/‖(z.2:ℝ) • (z.1:E)‖ from indicator_of_mem (hmem.mpr h) _]
      rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
        show fg z=⟪(z.1:E),e⟫ from if_pos h]
      field_simp
    · rw [show F ((z.2:ℝ) • (z.1:E))=0 from indicator_of_notMem (mt hmem.mp h) _,
        show fg z=0 from if_neg h]
  have hgg (z : sphere (0:E) 1 × Ioi (0:ℝ)) : G ((z.2:ℝ) • (z.1:E))=gg z := by
    have hu : ‖(z.1:E)‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp z.1.property
    have hr : 0<(z.2:ℝ) := z.2.property
    have hmem := tangentBall_mem_ray_iff e (z.1:E) he hu hr
    by_cases h : (z.2:ℝ)≤2*⟪(z.1:E),e⟫
    · rw [show G ((z.2:ℝ) • (z.1:E))=‖(z.2:ℝ) • (z.1:E)‖ from indicator_of_mem (hmem.mpr h) _,
        norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
        show gg z=(z.2:ℝ) from if_pos h]
    · rw [show G ((z.2:ℝ) • (z.1:E))=0 from indicator_of_notMem (mt hmem.mp h) _,
        show gg z=0 from if_neg h]
  have hFpolar := haar_integral_polar_full hd' F
  have hGpolar := haar_integral_polar_full hd' G
  change (∫ x,F x ∂μ) = ∫ z,F ((z.2:ℝ) • (z.1:E)) ∂σ.prod ν at hFpolar
  change (∫ x,G x ∂μ) = ∫ z,G ((z.2:ℝ) • (z.1:E)) ∂σ.prod ν at hGpolar
  simp_rw [hfg] at hFpolar
  simp_rw [hgg] at hGpolar
  have hFprod := haar_integrable_polar_full hd' F hFint
  have hGprod := haar_integrable_polar_full hd' G hGint
  change Integrable (fun z => F ((z.2:ℝ) • (z.1:E))) (σ.prod ν) at hFprod
  change Integrable (fun z => G ((z.2:ℝ) • (z.1:E))) (σ.prod ν) at hGprod
  simp_rw [hfg] at hFprod
  simp_rw [hgg] at hGprod
  rw [integral_prod _ hFprod] at hFpolar
  rw [integral_prod _ hGprod] at hGpolar
  have hInner (u : sphere (0:E) 1) :
      (∫ r : Ioi (0:ℝ),fg (u,r) ∂ν) =
      ((d+1)/(2*d))*(∫ r : Ioi (0:ℝ),gg (u,r) ∂ν) := by
    let c := ⟪(u:E),e⟫
    have hFeq : (fun r : Ioi (0:ℝ) => fg (u,r)) =
        fun r : Ioi (0:ℝ) => c*(if (r:ℝ)≤2*c then (r:ℝ)^0 else 0) := by
      funext r
      change (if (r:ℝ)≤2*c then c else 0) = _
      by_cases h : (r:ℝ)≤2*c <;> simp [h]
    have hGeq : (fun r : Ioi (0:ℝ) => gg (u,r)) =
        fun r : Ioi (0:ℝ) => if (r:ℝ)≤2*c then (r:ℝ)^1 else 0 := by
      funext r
      change (if (r:ℝ)≤2*c then (r:ℝ) else 0) = _
      simp
    rw [hFeq,hGeq,integral_const_mul]
    have h₀ := SharpVarianceLocal.polar_radial_power_integral n 0 (2*c)
    have h₁ := SharpVarianceLocal.polar_radial_power_integral n 1 (2*c)
    change (∫ r : Ioi (0:ℝ),if (r:ℝ)≤2*c then (r:ℝ)^0 else 0 ∂ν) = _ at h₀
    change (∫ r : Ioi (0:ℝ),if (r:ℝ)≤2*c then (r:ℝ)^1 else 0 ∂ν) = _ at h₁
    rw [h₀,h₁]
    simp only [Nat.add_zero,hD1,Nat.cast_add,Nat.cast_one]
    change c*((max 0 (2*c))^D/d) = (d+1)/(2*d)*((max 0 (2*c))^(D+1)/(d+1))
    by_cases hc : 0≤c
    · rw [max_eq_right (by linarith),pow_succ]
      field_simp
    · have hc' : 2*c≤0 := by linarith
      rw [max_eq_left hc',zero_pow hd'.ne',zero_pow (by omega : D+1≠0)]
      simp
  have hProd : (∫ u,∫ r,fg (u,r) ∂ν ∂σ)=
      ((d+1)/(2*d))*(∫ u,∫ r,gg (u,r) ∂ν ∂σ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hInner)
  change (∫ x : E in T,⟪x,e⟫/‖x‖ ∂μ)=((d+1)/(2*d))*(∫ x : E in T,‖x‖ ∂μ)
  rw [← integral_indicator hT,← integral_indicator hT]
  change (∫ x,F x ∂μ)=((d+1)/(2*d))*(∫ x,G x ∂μ)
  rw [hFpolar,hGpolar]
  exact hProd

#print axioms tangentBall_mem_ray_iff
#print axioms tangentBall_direction_moment_identity
end ConvexDistancePolar
