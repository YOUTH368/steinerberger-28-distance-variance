import ActualAngle
import AngularVariance

noncomputable section
open MeasureTheory

namespace ActualSphereAngle

theorem angular_factor_variance_approximation {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (hB : |B| ≤ 1) :
    let d : ℝ := (n:ℝ)+1
    let m := ∫ c, Real.sqrt (1-B*c) ∂angleLaw n
    |(1-m^2) - (B^2/(4*d)+7*B^4/(32*d^2))| ≤ 8/d^3 := by
  let _ := angleLaw_probability n
  have hsym : MeasurePreserving (fun x : ℝ => -x) (angleLaw n) (angleLaw n) :=
    ⟨measurable_neg, angleLaw_symmetric n⟩
  obtain ⟨h₂,h₄,h₆⟩ := angleLaw_two_four_six hn
  have e₂ : (n:ℝ)+1+2 = (n:ℝ)+3 := by ring
  have e₄ : (n:ℝ)+1+4 = (n:ℝ)+5 := by ring
  dsimp only
  exact VarianceAngularAsymptotics.angular_factor_conditional_variance_remainder (angleLaw n)
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) hB (ae_angleLaw_le_one n) hsym h₂
    (by rwa [e₂]) (by rwa [e₂,e₄])

#print axioms angular_factor_variance_approximation
end ActualSphereAngle
