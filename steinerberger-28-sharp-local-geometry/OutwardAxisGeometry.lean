/- SPDX-License-Identifier: MIT -/
import OutwardCanonicalAxis
import SharpFullProfileEndpoint
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual chosen Haar-isometric axial coordinate equals the inner
product with that unit axis. -/
theorem canonicalAxisCoordinates_fst (e:E) (he:‖e‖=1) (x:E) :
    (canonicalAxisCoordinates e he x).1=⟪x,e⟫_ℝ := by
  let F := canonicalAxisCoordinates e he
  obtain ⟨_,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have h := hN (x-e)
  rw [map_sub,hFe,norm_sub_sq_real,he] at h
  change ((F x).1-1)^2+‖(F x).2-0‖^2=‖x‖^2-2*⟪x,e⟫_ℝ+(1:ℝ)^2 at h
  rw [sub_zero] at h
  nlinarith only [h,hN x]

/-- Exact scaled coordinates of a second attaining apex relative to
the first unit axis. The horizontal radius contains the angular
separation information without an angle or a chosen coordinate chart. -/
theorem second_apex_scaled_coordinates
    (e f:E) (he:‖e‖=1) (hf:‖f‖=1) {h:ℝ} (hh:0<h) :
    let F := canonicalAxisCoordinates e he
    let p := F ((1+h)•f)
    let y := (Real.sqrt h)⁻¹•p.2
    let z := (p.1-1)/h
    let δ := ‖e-f‖
    z=1-(1+h)*δ^2/(2*h) ∧
    ‖y‖^2=(1+h)^2*(δ^2/h)*(1-δ^2/4) ∧
    z+‖y‖^2/2=1+h*(1-z^2)/2 ∧
    (Real.sqrt h)•y=p.2 := by
  dsimp only
  let F := canonicalAxisCoordinates e he
  let p := F ((1+h)•f)
  let y := (Real.sqrt h)⁻¹•p.2
  let z := (p.1-1)/h
  let δ := ‖e-f‖
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hi : ⟪f,e⟫_ℝ=1-δ^2/2 := by
    have h := norm_sub_sq_real e f
    rw [he,hf,←real_inner_comm e f] at h
    change δ^2=(1:ℝ)^2-2*⟪f,e⟫_ℝ+1^2 at h
    linarith
  have hfst : p.1=(1+h)*(1-δ^2/2) := by
    unfold p F
    rw [canonicalAxisCoordinates_fst,real_inner_smul_left,hi]
  have hnorm : p.1^2+‖p.2‖^2=(1+h)^2 := by
    unfold p F
    rw [hN,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1+h),hf,mul_one]
  have hZ : z=1-(1+h)*δ^2/(2*h) := by
    unfold z
    rw [hfst]
    field_simp
    ring
  have hYaux : ‖y‖^2=‖p.2‖^2/h := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,
      inv_pow,Real.sq_sqrt hh.le]
    ring
  have hY : ‖y‖^2=(1+h)^2*(δ^2/h)*(1-δ^2/4) := by
    rw [hYaux]
    apply (div_eq_iff hh.ne').2
    rw [hfst] at hnorm
    field_simp
    nlinarith only [hnorm]
  have hZaux : p.1=1+h*z := by unfold z; field_simp; ring
  have hEnergy : z+‖y‖^2/2=1+h*(1-z^2)/2 := by
    have H := congrArg (fun x:ℝ=>h*x) hYaux
    rw [mul_div_cancel₀ _ hh.ne'] at H
    rw [hZaux] at hnorm
    apply (mul_left_cancel₀ hh.ne')
    nlinarith only [hnorm,H]
  have hRepr : (Real.sqrt h)•y=p.2 := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne',one_smul]
  exact ⟨hZ,hY,hEnergy,hRepr⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.canonicalAxisCoordinates_fst
#print axioms OutwardTopGraph.second_apex_scaled_coordinates
