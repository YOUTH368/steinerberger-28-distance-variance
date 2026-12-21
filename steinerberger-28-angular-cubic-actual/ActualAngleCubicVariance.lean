/- SPDX-License-Identifier: MIT -/
import ActualAngle
import AngularCubic
import HeightEighth

set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric DistanceVariancePolar VarianceSphereHeight

namespace ActualSphereAngle

theorem angleLaw_eighth {n : ℕ} (hn : 2 ≤ n) :
    (∫ x : ℝ, x^8 ∂angleLaw n) = 105/((n+1:ℝ)*(n+3)*(n+5)*(n+7)) := by
  let _ : IsProbabilityMeasure (sphereAmbientLaw (Space n)) := sphereAmbientLaw_probability _
  have hc : sphereHeightConstant n * SphereEvenMoment.weighted n 0 = 1 := by
    have h := sphere_height_monomial hn 0
    change (∫ x : Space n, x.snd^0 ∂sphereAmbientLaw (Space n)) =
      sphereHeightConstant n * SphereEvenMoment.weighted n 0 at h
    simpa only [pow_zero, MeasureTheory.integral_const, probReal_univ, one_smul] using h.symm
  rw [angleLaw_moment_eq_height]
  change (∫ x : Space n, x.snd^8 ∂sphereAmbientLaw (Space n)) = _
  rw [sphere_height_monomial hn 8]
  exact SphereEvenMoment.normalized_eight hn hc

theorem angular_factor_mean_cubic {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (hB : |B| ≤ 1) :
    let d : ℝ := (n:ℝ)+1
    let m := ∫ c, Real.sqrt (1-B*c) ∂angleLaw n
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
    0 ≤ p-m ∧ p-m ≤ 105*B^8/(4*(d*(d+2)*(d+4)*(d+6))) := by
  let _ := angleLaw_probability n
  have hsym : MeasurePreserving (fun x : ℝ => -x) (angleLaw n) (angleLaw n) :=
    ⟨measurable_neg, angleLaw_symmetric n⟩
  obtain ⟨h₂,h₄,h₆⟩ := angleLaw_two_four_six hn
  have h₈ := angleLaw_eighth hn
  have e₂ : (n:ℝ)+1+2 = (n:ℝ)+3 := by ring
  have e₄ : (n:ℝ)+1+4 = (n:ℝ)+5 := by ring
  have e₆ : (n:ℝ)+1+6 = (n:ℝ)+7 := by ring
  dsimp only
  exact VarianceAngularCubic.angular_cubic_remainder_of_moments (angleLaw n) hB
    (ae_angleLaw_le_one n) hsym h₂ (by rwa [e₂]) (by rwa [e₂,e₄]) (by rwa [e₂,e₄,e₆])

#print axioms angleLaw_eighth
#print axioms angular_factor_mean_cubic
/-- The true spherical angular variance factor differs from the square
of the cubic mean approximation by a one-sided explicit remainder. -/
theorem angular_variance_from_cubic_mean {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ} (hB : |B| ≤ 1) :
    let d : ℝ := (n:ℝ)+1
    let m := ∫ c, Real.sqrt (1-B*c) ∂angleLaw n
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
    0 ≤ (1-m^2)-(1-p^2) ∧
      (1-m^2)-(1-p^2) ≤ 105*B^8/(2*(d*(d+2)*(d+4)*(d+6))) := by
  let d : ℝ := (n:ℝ)+1
  let m := ∫ c, Real.sqrt (1-B*c) ∂angleLaw n
  let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
  let E := 105*B^8/(4*(d*(d+2)*(d+4)*(d+6)))
  change 0 ≤ (1-m^2)-(1-p^2) ∧ (1-m^2)-(1-p^2) ≤ _
  obtain ⟨h₀,h₁⟩ : 0 ≤ p-m ∧ p-m ≤ E := angular_factor_mean_cubic hn hB
  have hd : 0 < d := by dsimp [d]; positivity
  have hm : 0 ≤ m := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hp : p ≤ 1 := by
    dsimp [p]
    have h₂ : 0 ≤ B^2/(8*d) := by positivity
    have h₄ : 0 ≤ 15*B^4/(128*(d*(d+2))) := by positivity
    have h₆ : 0 ≤ 315*B^6/(1024*(d*(d+2)*(d+4))) := by positivity
    linarith
  have hpm : 0 ≤ p+m := by linarith
  have hpm₂ : p+m ≤ 2 := by linarith
  have hrewrite : (1-m^2)-(1-p^2) = (p-m)*(p+m) := by ring
  rw [hrewrite]
  refine ⟨mul_nonneg h₀ hpm, ?_⟩
  calc
    (p-m)*(p+m) ≤ E*2 := mul_le_mul h₁ hpm₂ hpm (h₀.trans h₁)
    _ = _ := by dsimp [E,d]; field_simp; ring

#print axioms angular_variance_from_cubic_mean
end ActualSphereAngle
