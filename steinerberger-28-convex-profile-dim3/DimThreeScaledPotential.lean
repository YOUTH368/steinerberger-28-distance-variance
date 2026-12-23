/- SPDX-License-Identifier: MIT -/
import DimThreeAxialPotential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dilation on the underlying law preserves the squared-radius concavity of a norm potential. -/
theorem scaled_radius_potential_eq (μ : Measure E) (e : E) {r : ℝ} (hr : 0 < r)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : E, ‖Real.sqrt s • e - z‖ ∂(μ.map (fun x : E => r • x))) =
      r * (∫ z : E, ‖Real.sqrt (s/r^2) • e - z‖ ∂μ) := by
  have hg : Continuous (fun z : E => ‖Real.sqrt s • e-z‖) := by fun_prop
  rw [integral_map (by fun_prop : Measurable (fun x : E => r • x)).aemeasurable
    hg.stronglyMeasurable.aestronglyMeasurable]
  have hsq : Real.sqrt s = r*Real.sqrt (s/r^2) := by
    rw [Real.sqrt_div hs, Real.sqrt_sq hr.le]
    field_simp
  simp_rw [hsq, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [integral_const_mul]

theorem scaled_radius_potential_concave (μ : Measure E) (e : E) {r : ℝ} (hr : 0 < r)
    (hC : ConcaveOn ℝ (Ici 0) (fun s : ℝ => ∫ z : E, ‖Real.sqrt s • e-z‖ ∂μ)) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : E, ‖Real.sqrt s • e - z‖ ∂(μ.map (fun x : E => r • x))) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hxy : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
  dsimp only
  rw [scaled_radius_potential_eq μ e hr hx', scaled_radius_potential_eq μ e hr hy',
    scaled_radius_potential_eq μ e hr hxy]
  have h := hC.2 (show x/r^2 ∈ Ici 0 from div_nonneg hx' (sq_nonneg _))
    (show y/r^2 ∈ Ici 0 from div_nonneg hy' (sq_nonneg _)) ha hb hab
  have heq : (a • x + b • y)/r^2 = a • (x/r^2)+b • (y/r^2) := by
    simp only [smul_eq_mul]
    ring
  rw [heq]
  dsimp only at h
  simp only [smul_eq_mul] at h ⊢
  nlinarith only [mul_le_mul_of_nonneg_left h hr.le]

open VarianceDThree
theorem axis_eq_smul_axis_one (s : ℝ) : axis s = s • axis 1 := by
  change WithLp.toLp 2 ((0:ℂ),s) = s • WithLp.toLp 2 ((0:ℂ),(1:ℝ))
  rw [← WithLp.toLp_smul]
  simp

theorem norm_axis_one : ‖axis 1‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg (axis 1))]
  rw [WithLp.prod_norm_sq_eq_of_L2]
  norm_num [axis, toSpace]

theorem threeBallActualClosedScaledPotential_concave {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : Space, ‖Real.sqrt s • axis 1-z‖
        ∂((((volume : Measure Space) (closedBall 0 1))⁻¹ •
          volume.restrict (closedBall 0 1 : Set Space)).map (fun x : Space => r • x))) := by
  apply scaled_radius_potential_concave _ _ hr
  apply threeBallActualClosedAxialPotential_concave.congr
  intro s _
  dsimp only
  rw [axis_eq_smul_axis_one (Real.sqrt s)]

#print axioms scaled_radius_potential_concave
#print axioms norm_axis_one
#print axioms threeBallActualClosedScaledPotential_concave
end ConvexDistancePolar
