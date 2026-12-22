/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace VarianceMixture

theorem inverse_power_tangent (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    1 + a*(1-s) ≤ s^(-a) := by
  rw [Real.rpow_def_of_pos hs]
  have hlog := Real.log_le_sub_one_of_pos hs
  have hexp := Real.add_one_le_exp ((Real.log s)*(-a))
  nlinarith only [mul_le_mul_of_nonneg_left hlog ha, hexp]

/-- Scaled inverse-moment cap, useful if the star-shaped region is
contained in a reference unit ball but has smaller volume. -/
theorem mean_ge_of_inverse_power_cap (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a k : ℝ) (ha : 0 < a) (hk : 0 < k) (hs : ∀ᵐ s ∂ν, 0 < s)
    (hI : Integrable (fun s : ℝ => s) ν)
    (hInv : Integrable (fun s : ℝ => s^(-a)) ν)
    (hCap : (∫ s, s^(-a) ∂ν) ≤ k^(-a)) :
    k ≤ ∫ s, s ∂ν := by
  have hkpow : 0 < k^(-a) := Real.rpow_pos_of_pos hk _
  have hTan (s : ℝ) (h : 0 < s) :
      k^(-a)*(1+a*(1-s/k)) ≤ s^(-a) := by
    have h₁ := inverse_power_tangent a (s/k) ha.le (div_pos h hk)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hkpow.le
    rw [Real.div_rpow h.le hk.le] at h₂
    calc
      _ ≤ k^(-a)*(s^(-a)/k^(-a)) := h₂
      _ = _ := by field_simp [hkpow.ne']
  have hRatio : Integrable (fun s : ℝ => s/k) ν := by
    simpa only [div_eq_mul_inv] using hI.mul_const k⁻¹
  have hInner : Integrable (fun s : ℝ => a*(1-s/k)) ν :=
    ((integrable_const 1).sub hRatio).const_mul a
  have hTanI : Integrable (fun s : ℝ => k^(-a)*(1+a*(1-s/k))) ν :=
    ((integrable_const 1).add hInner).const_mul _
  have hTanInt := integral_mono_ae hTanI hInv (by
    filter_upwards [hs] with s h
    exact hTan s h)
  rw [integral_const_mul, integral_add (integrable_const 1) hInner,
    integral_const_mul, integral_sub (integrable_const 1) hRatio,
    integral_div] at hTanInt
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hTanInt
  have hle : 1+a*(1-(∫ s, s ∂ν)/k) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hkpow).mp
    simpa only [mul_one] using hTanInt.trans hCap
  have hratio : 1 ≤ (∫ s, s ∂ν)/k := by
    by_contra! h
    have hpos := mul_pos ha (sub_pos.mpr h)
    linarith only [hle,hpos]
  simpa only [one_mul] using (le_div_iff₀ hk).mp hratio

/-- Probability law of positive squared radial scale with inverse-moment
cap at most one has mean squared scale at least one. -/
theorem mean_ge_one_of_inverse_power_cap (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a : ℝ) (ha : 0<a) (hs : ∀ᵐ s ∂ν, 0<s)
    (hI : Integrable (fun s : ℝ => s) ν)
    (hInv : Integrable (fun s : ℝ => s^(-a)) ν)
    (hCap : (∫ s, s^(-a) ∂ν) ≤ 1) :
    1 ≤ ∫ s, s ∂ν := by
  exact mean_ge_of_inverse_power_cap ν a 1 ha zero_lt_one hs hI hInv (by simpa using hCap)

#print axioms mean_ge_of_inverse_power_cap

#print axioms inverse_power_tangent
#print axioms mean_ge_one_of_inverse_power_cap
end VarianceMixture
