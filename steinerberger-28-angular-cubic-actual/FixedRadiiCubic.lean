/- SPDX-License-Identifier: MIT -/
import ShellAngleKernel
import ActualAngleCubicVariance

set_option warningAsError true
noncomputable section
open Set MeasureTheory Metric DistanceVariancePolar VarianceSphereHeight

namespace ShellAngleKernel

/-- For two fixed positive radii, the mean Euclidean distance between
independent uniform directions has a one-sided cubic angular approximation. -/
theorem fixed_radii_distance_mean_error {n : ℕ} (hn : 2 ≤ n)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let d : ℝ := (n:ℝ)+1
    let S := r^2+s^2
    let B := 2*r*s/S
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
    let actual := ∫ ω : sphere (0:Space n) 1,
      ∫ η : sphere (0:Space n) 1, ‖r • ω.1 - s • η.1‖
      ∂sphereLaw (Space n) ∂sphereLaw (Space n)
    let approx := Real.sqrt S * p
    0 ≤ approx-actual ∧
      approx-actual ≤ Real.sqrt S * (105*B^8/(4*(d*(d+2)*(d+4)*(d+6)))) := by
  let d : ℝ := (n:ℝ)+1
  let S := r^2+s^2
  let B := 2*r*s/S
  let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
  let m := ∫ u, Real.sqrt (1-B*u) ∂ActualSphereAngle.angleLaw n
  let E := 105*B^8/(4*(d*(d+2)*(d+4)*(d+6)))
  change 0 ≤ Real.sqrt S * p - _ ∧ Real.sqrt S * p - _ ≤ Real.sqrt S * E
  have hActual := sphere_pair_mean_factor (Space n) hr hs
  dsimp only at hActual
  rw [dotLaw_space_eq_angleLaw n] at hActual
  rw [hActual]
  change 0 ≤ Real.sqrt S * p - Real.sqrt S*m ∧ Real.sqrt S * p - Real.sqrt S*m ≤ _
  obtain ⟨h₀,h₁⟩ : 0 ≤ p-m ∧ p-m ≤ E :=
    ActualSphereAngle.angular_factor_mean_cubic hn (ratio_abs_le_one hr hs)
  rw [← mul_sub]
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) h₀, mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)⟩

#print axioms fixed_radii_distance_mean_error
end ShellAngleKernel
