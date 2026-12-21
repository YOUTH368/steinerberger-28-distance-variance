/- SPDX-License-Identifier: MIT -/
import ActualAngle

set_option warningAsError true

open Set MeasureTheory Metric DistanceVariancePolar
open scoped InnerProductSpace

namespace ShellAngleKernel
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def dotLaw : Measure ℝ :=
  ((sphereAmbientLaw E).prod (sphereAmbientLaw E)).map (fun p : E×E => ⟪p.1,p.2⟫_ℝ)

theorem dotLaw_eq_sphereSubtype :
    dotLaw E = ((sphereLaw E).prod (sphereLaw E)).map
      (fun p : sphere (0:E) 1 × sphere (0:E) 1 => ⟪p.1.1,p.2.1⟫_ℝ) := by
  let _ := sphereLaw_probability E
  unfold dotLaw sphereAmbientLaw
  rw [Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map (by fun_prop) (measurable_subtype_coe.prodMap measurable_subtype_coe)]
  rfl

/-- Exact angular distance integral at two arbitrary positive radii. -/
theorem sphere_pair_mean_factor {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let S := r^2+s^2
    let B := 2*r*s/S
    (∫ ω : sphere (0:E) 1, ∫ η : sphere (0:E) 1, ‖r • ω.1 - s • η.1‖
      ∂sphereLaw E ∂sphereLaw E) =
      Real.sqrt S * ∫ z, Real.sqrt (1-B*z) ∂dotLaw E := by
  let S := r^2+s^2
  let B := 2*r*s/S
  change _ = Real.sqrt S * ∫ z, Real.sqrt (1-B*z) ∂dotLaw E
  let ωσ := sphereLaw E
  let _ := sphereLaw_probability E
  let f := fun p : sphere (0:E) 1 × sphere (0:E) 1 => ‖r • p.1.1 - s • p.2.1‖
  have hI : Integrable f (ωσ.prod ωσ) := by
    apply (integrable_const (r+s)).mono' (by unfold f; fun_prop)
    filter_upwards with p
    rw [Real.norm_of_nonneg (show 0 ≤ f p from norm_nonneg _)]
    unfold f
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp p.1.2,
        mem_sphere_zero_iff_norm.mp p.2.2, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg hs.le, mul_one, mul_one])
  change (∫ ω, ∫ η, f (ω,η) ∂ωσ ∂ωσ) = _
  rw [← integral_prod f hI, dotLaw_eq_sphereSubtype E, integral_map
    (by fun_prop : Measurable (fun p : sphere (0:E) 1 × sphere (0:E) 1 =>
       ⟪p.1.1,p.2.1⟫_ℝ)).aemeasurable
    (by fun_prop : Continuous (fun z : ℝ => Real.sqrt (1-B*z))).aestronglyMeasurable,
    ← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  change f p = Real.sqrt S * Real.sqrt (1-B*⟪p.1.1,p.2.1⟫_ℝ)
  rw [← Real.sqrt_mul (by dsimp [S]; positivity)]
  have hS : S ≠ 0 := by dsimp [S]; positivity
  have he : (f p)^2 = S*(1-B*⟪p.1.1,p.2.1⟫_ℝ) := by
    unfold f
    rw [norm_sub_sq_real, norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp p.1.2,
       mem_sphere_zero_iff_norm.mp p.2.2, Real.norm_of_nonneg hr.le,
       Real.norm_of_nonneg hs.le, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right]
    dsimp [B]
    field_simp [hS]
    dsimp [S]
    ring
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem ratio_abs_le_one {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |2*r*s/(r^2+s^2)| ≤ 1 := by
  have hS : 0 < r^2+s^2 := by positivity
  rw [abs_of_nonneg (by positivity), div_le_one hS]
  nlinarith [sq_nonneg (r-s)]

theorem dotLaw_space_eq_angleLaw (n : ℕ) :
    dotLaw (VarianceSphereHeight.Space n) = ActualSphereAngle.angleLaw n := rfl

#print axioms ratio_abs_le_one
#print axioms dotLaw_space_eq_angleLaw
#print axioms dotLaw_eq_sphereSubtype
#print axioms sphere_pair_mean_factor

end
end ShellAngleKernel

