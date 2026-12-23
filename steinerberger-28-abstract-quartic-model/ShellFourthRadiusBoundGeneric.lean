/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
namespace ShellVarianceFourth

private theorem exp_cubic_error {x : ℝ} (hx : |x|≤1) :
    |Real.exp x-(1+x+x^2/2+x^3/6)|≤3*x^4 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 4
  have hc : Complex.exp (x:ℂ) - ∑ m ∈ Finset.range 4, (x:ℂ)^m / m.factorial =
      ((Real.exp x-(1+x+x^2/2+x^3/6):ℝ):ℂ) := by
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial,Complex.ofReal_exp]
  rw [hc,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h' := h
  have he : Real.exp |x|≤3 := by
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := |x|) (by simpa using hx))).2
    have hh2 : |x|^2≤|x| := by nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    linarith only [hh,hh2,hx]
  have hh := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) 4)
  rw [← abs_pow] at hh
  rw [abs_of_nonneg (by positivity : 0≤x^4)] at hh
  rw [← abs_pow,abs_of_nonneg (by positivity : 0≤x^4)] at h'
  exact h'.trans (by linarith only [hh])

theorem radius_squared_fourth_bound {t L U : ℝ}
    (ht : 0≤t) (hL : 0≤L) (hLU : L≤U) (hsmall : 2*t*U≤1) :
    |Real.exp (2*t*L)|≤3 ∧
      |Real.exp (2*t*L)-(1+2*L*t+2*L^2*t^2+(4/3)*L^3*t^3)|≤48*U^4*t^4 := by
  let x := 2*t*L
  have hx : 0≤x := by dsimp [x]; positivity
  have hxU : x≤2*t*U := mul_le_mul_of_nonneg_left hLU (by positivity)
  have hx1 := hxU.trans hsmall
  have hxabs : |x|≤1 := by rwa [abs_of_nonneg hx]
  have hTaylor := exp_cubic_error hxabs
  have hx2 : x^2≤x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hxabs)).2
  have hE : Real.exp x≤3 := by linarith only [he,hx2,hx1]
  refine ⟨by rw [abs_of_pos (Real.exp_pos _)]; exact hE,?_⟩
  change |Real.exp x-(1+2*L*t+2*L^2*t^2+(4/3)*L^3*t^3)|≤_
  rw [show 1+2*L*t+2*L^2*t^2+(4/3)*L^3*t^3=1+x+x^2/2+x^3/6 by dsimp [x]; ring]
  have h4 := pow_le_pow_left₀ hx hxU 4
  nlinarith only [hTaylor,h4]

#print axioms radius_squared_fourth_bound
end ShellVarianceFourth
