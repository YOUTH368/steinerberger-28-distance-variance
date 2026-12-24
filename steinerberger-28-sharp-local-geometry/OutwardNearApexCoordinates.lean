/- SPDX-License-Identifier: MIT -/
import OutwardAxisGeometry
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact scaled coordinates of a second attaining apex relative to
the first unit axis. The horizontal radius contains the angular
separation information without an angle or a chosen coordinate chart. -/
theorem near_second_apex_scaled_coordinates
    (e f:E) (he:‖e‖=1) (hf:‖f‖=1) {h r debt:ℝ} (hh:0<h) (hr:0≤r) (hrEq:r=1+h*(1-debt)) :
    let F := canonicalAxisCoordinates e he
    let p := F (r•f)
    let y := (Real.sqrt h)⁻¹•p.2
    let z := (p.1-1)/h
    let δ := ‖e-f‖
    z=1-debt-r*δ^2/(2*h) ∧
    ‖y‖^2=r^2*(δ^2/h)*(1-δ^2/4) ∧
    1-debt-h*z^2/2≤z+‖y‖^2/2 ∧
    (Real.sqrt h)•y=p.2 := by
  dsimp only
  let F := canonicalAxisCoordinates e he
  let p := F (r•f)
  let y := (Real.sqrt h)⁻¹•p.2
  let z := (p.1-1)/h
  let δ := ‖e-f‖
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hi : ⟪f,e⟫_ℝ=1-δ^2/2 := by
    have h := norm_sub_sq_real e f
    rw [he,hf,←real_inner_comm e f] at h
    change δ^2=(1:ℝ)^2-2*⟪f,e⟫_ℝ+1^2 at h
    linarith
  have hfst : p.1=r*(1-δ^2/2) := by
    unfold p F
    rw [canonicalAxisCoordinates_fst,real_inner_smul_left,hi]
  have hnorm : p.1^2+‖p.2‖^2=r^2 := by
    unfold p F
    rw [hN,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hf,mul_one]
  have hZ : z=1-debt-r*δ^2/(2*h) := by
    unfold z
    rw [hfst,hrEq]
    field_simp
    ring
  have hYaux : ‖y‖^2=‖p.2‖^2/h := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,
      inv_pow,Real.sq_sqrt hh.le]
    ring
  have hY : ‖y‖^2=r^2*(δ^2/h)*(1-δ^2/4) := by
    rw [hYaux]
    apply (div_eq_iff hh.ne').2
    rw [hfst] at hnorm
    field_simp
    nlinarith only [hnorm]
  have hZaux : p.1=1+h*z := by unfold z; field_simp; ring
  have hEnergy : 1-debt-h*z^2/2≤z+‖y‖^2/2 := by
    have H := congrArg (fun x:ℝ=>h*x) hYaux
    rw [mul_div_cancel₀ _ hh.ne'] at H
    rw [hZaux] at hnorm
    rw [hrEq] at hnorm
    apply le_of_mul_le_mul_left _ hh
    nlinarith only [hnorm,H,mul_nonneg (sq_nonneg h) (sq_nonneg (1-debt))]
  have hRepr : (Real.sqrt h)•y=p.2 := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne',one_smul]
  exact ⟨hZ,hY,hEnergy,hRepr⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.near_second_apex_scaled_coordinates
