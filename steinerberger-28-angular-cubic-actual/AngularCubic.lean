/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
import Octic

set_option warningAsError true
noncomputable section
open MeasureTheory

namespace VarianceAngularCubic

def symSqrt (x : ℝ) : ℝ := (Real.sqrt (1+x)+Real.sqrt (1-x))/2

theorem angular_mean_eq_symSqrt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    (∫ x, Real.sqrt (1-B*x) ∂μ) = ∫ x, symSqrt (B*x) ∂μ := by
  have hbx : ∀ᵐ x ∂μ, |B*x| ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have i₁ : Integrable (fun x => Real.sqrt (1+B*x)) μ := by
    refine (integrable_const (Real.sqrt 2)).mono' (by fun_prop) ?_
    filter_upwards [hbx] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).2])
  have i₂ : Integrable (fun x => Real.sqrt (1-B*x)) μ := by
    refine (integrable_const (Real.sqrt 2)).mono' (by fun_prop) ?_
    filter_upwards [hbx] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).1])
  have he : (∫ x, Real.sqrt (1+B*x) ∂μ) = ∫ x, Real.sqrt (1-B*x) ∂μ := by
    have h := hn.integral_comp measurableEmbedding_neg (fun x => Real.sqrt (1-B*x))
    simpa only [mul_neg, sub_neg_eq_add] using h
  unfold symSqrt
  rw [integral_div, integral_add i₁ i₂, he]
  ring


theorem angular_cubic_remainder_of_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x, x^8 ∂μ = 105/(d*(d+2)*(d+4)*(d+6))) :
    let m := ∫ x, Real.sqrt (1-B*x) ∂μ
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))
    0 ≤ p-m ∧ p-m ≤ 105*B^8/(4*(d*(d+2)*(d+4)*(d+6))) := by
  dsimp only
  rw [angular_mean_eq_symSqrt μ hB hs hn]
  have hbx : ∀ᵐ x ∂μ, |B*x| ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have hi : Integrable (fun x => symSqrt (B*x)) μ := by
    apply (integrable_const (Real.sqrt 2)).mono' (by unfold symSqrt; fun_prop)
    filter_upwards [hbx] with x hx
    have h₁ := Real.sqrt_le_sqrt (show 1+B*x ≤ 2 by linarith [(abs_le.mp hx).2])
    have h₂' := Real.sqrt_le_sqrt (show 1-B*x ≤ 2 by linarith [(abs_le.mp hx).1])
    rw [Real.norm_of_nonneg (by unfold symSqrt; positivity)]
    unfold symSqrt
    linarith
  have hp (k : ℕ) : Integrable (fun x : ℝ => x^k) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx k
  let p := fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6
  have ip₂ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2) μ :=
    (integrable_const (1:ℝ)).sub ((hp 2).const_mul _)
  have ip₄ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4) μ :=
    ip₂.sub ((hp 4).const_mul _)
  have ip : Integrable p μ := ip₄.sub ((hp 6).const_mul _)
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hpval : (∫ x, p x ∂μ) =
      1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4))) := by
    dsimp [p]
    rw [integral_sub ip₄ ((hp 6).const_mul (21*B^6/1024)),
      integral_sub ip₂ ((hp 4).const_mul (5*B^4/128)),
      integral_sub (integrable_const (1:ℝ)) ((hp 2).const_mul (B^2/8))]
    simp only [integral_const, hμ, one_smul, integral_const_mul, h₂, h₄, h₆]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hpval, ← integral_sub ip hi]
  have hae : ∀ᵐ x ∂μ,
      0 ≤ p x-symSqrt (B*x) ∧ p x-symSqrt (B*x) ≤ (B^8/4)*x^8 := by
    filter_upwards [hbx] with x hx
    have hh := ShellAngularOctic.symmetric_sqrt_octic hx
    change 0 ≤ 1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-symSqrt (B*x) ∧
      1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-symSqrt (B*x) ≤ (1/4 : ℝ)*(B*x)^8 at hh
    rw [show 1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024 = p x by dsimp [p]; ring,
      show (1/4 : ℝ)*(B*x)^8 = (B^8/4)*x^8 by ring] at hh
    exact hh
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ hx => hx.1), ?_⟩
  calc
    _ ≤ ∫ x, (B^8/4)*x^8 ∂μ :=
      integral_mono_ae (ip.sub hi) ((hp 8).const_mul _) (hae.mono fun _ hx => hx.2)
    _ = _ := by rw [integral_const_mul,h₈]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

#print axioms angular_cubic_remainder_of_moments
end VarianceAngularCubic
