/- SPDX-License-Identifier: MIT -/
import NegativeRadialProjectionDefs
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every vector in the scaled transverse disk has a genuine positively
oriented unit representative, without an angular approximation. -/
theorem projected_unit_ray_parametrization (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (y:(ℝ∙e)ᗮ) (hy:h*‖y‖^2≤1) :
    ∃ f:E, ‖f‖=1 ∧ 0≤⟪f,e⟫_ℝ ∧
      y=(Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2 := by
  let F := canonicalAxisCoordinates e he
  let a := Real.sqrt (1-h*‖y‖^2)
  let f := F.symm (a,Real.sqrt h•y)
  have hFf : F f=(a,Real.sqrt h•y) := F.apply_symm_apply _
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hn := hN f
  rw [hFf] at hn
  change a^2+‖Real.sqrt h•y‖^2=‖f‖^2 at hn
  have ha2 : a^2=1-h*‖y‖^2 := Real.sq_sqrt (sub_nonneg.mpr hy)
  have hY : ‖Real.sqrt h•y‖^2=h*‖y‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
  have hf : ‖f‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (show (0:ℝ)≤1 by norm_num)).1
    linarith
  have hDot : 0≤⟪f,e⟫_ℝ := by
    rw [←canonicalAxisCoordinates_fst e he f]
    change 0≤(F f).1
    rw [hFf]
    exact Real.sqrt_nonneg _
  refine ⟨f,hf,hDot,?_⟩
  change y=(Real.sqrt h)⁻¹•(F f).2
  rw [hFf,smul_smul,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hh),one_smul]

/-- The true top-radius strict sublevel at the exact transverse
coordinate of a chosen inward ray forces genuine nonmembership. -/
theorem strict_top_radius_forces_missing_ray
    (K:Set E) (hc:IsCompact K) (e:E) (he:‖e‖=1)
    {h s:ℝ} (hh:0<h) (hs:0<s) (f:E) (hf:‖f‖=1) (hdot:0≤⟪f,e⟫_ℝ)
    (hTop:0≤top (axisProductBody K e he) (s•(canonicalAxisCoordinates e he f).2))
    (hQ:‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2)‖<s) :
    s•f∉K := by
  let F := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  let y := s•(Real.sqrt h)⁻¹•(F f).2
  have hcP : IsCompact Kp := hc.image F.toLinearMap.continuous_of_finiteDimensional
  have hY : Real.sqrt h•y=s•(F f).2 := by
    unfold y
    rw [smul_smul,smul_smul]
    congr 1
    field_simp [Real.sqrt_ne_zero'.mpr hh]
  intro hm
  have hmP : (s*(F f).1,s•(F f).2)∈Kp := by
    refine ⟨s•f,hm,?_⟩
    change F (s•f)=_
    rw [map_smul]
    rfl
  have hTopLe : s*(F f).1≤top Kp (s•(F f).2) := le_top_of_mem Kp hcP hmP
  have hz : 0≤s*(F f).1 := by
    rw [canonicalAxisCoordinates_fst e he f]
    exact mul_nonneg hs.le hdot
  have ht2 : (s*(F f).1)^2≤(top Kp (s•(F f).2))^2 := (sq_le_sq₀ hz hTop).2 hTopLe
  let p := axisTopPoint K e he h y
  have hFp : F p=(top Kp (Real.sqrt h•y),Real.sqrt h•y) := by unfold p axisTopPoint; exact F.apply_symm_apply _
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hpN := hN p
  rw [hFp,hY] at hpN
  change (top Kp (s•(F f).2))^2+‖s•(F f).2‖^2=‖p‖^2 at hpN
  have hnf := hN f
  rw [hf] at hnf
  have hsN : ‖s•(F f).2‖^2=s^2*‖(F f).2‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow]
  rw [hsN] at hpN
  have hp2 : s^2≤‖p‖^2 := by nlinarith [congrArg (fun z:ℝ=>s^2*z) hnf]
  have hq2 : ‖p‖^2<s^2 := (sq_lt_sq₀ (norm_nonneg _) hs.le).2 hQ
  linarith

#print axioms projected_unit_ray_parametrization
#print axioms strict_top_radius_forces_missing_ray
end SharpMomentGeometry
