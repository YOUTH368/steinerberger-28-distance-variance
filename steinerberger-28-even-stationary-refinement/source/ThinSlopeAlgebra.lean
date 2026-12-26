/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace VarianceQuantitativeConcavity
/-- Algebraic comparison from the exact thin-window radial and angular factor bound. -/
theorem thin_slope_lt_of_exact_bound {d a R H M slope Er δ : ℝ}
    (ha : 0 ≤ a) (hRa : a<R)
    (hM₀ : 0≤M) (hH₀ : 0≤H) (hEr₀ : 0≤Er)
    (hM : M≤2*H*Er) (hS : slope≤2*H*(R-a))
    (hH : H ≤ Real.sqrt ((1+δ^2)/2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d)))
    (hbound : (1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d))^2*
       (2*Er/(R+a)) < 1) :
    M*slope<R^2-a^2 := by
  have hv : 0<R+a := by linarith
  have hgap : 0<R-a := sub_pos.mpr hRa
  have h1 := (mul_le_mul_of_nonneg_left hS hM₀).trans
    (mul_le_mul_of_nonneg_right hM (by positivity : 0≤2*H*(R-a)))
  have hHH := pow_le_pow_left₀ hH₀ hH 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hHH
  have hA : 2*H^2≤(1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*d))^2 := by
    linarith only [hHH]
  have hB := mul_le_mul_of_nonneg_right hA (show 0≤2*Er/(R+a) by positivity)
  have hP := mul_lt_mul_of_pos_right (hB.trans_lt hbound)
    (show 0<(R-a)*(R+a) by positivity)
  have hQ : 2*H^2*(2*Er/(R+a))*((R-a)*(R+a)) =
      (2*H*Er)*(2*H*(R-a)) := by field_simp [hv.ne']
  rw [hQ] at hP
  have hE : 1*((R-a)*(R+a))=R^2-a^2 := by ring
  rw [hE] at hP
  exact h1.trans_lt hP
#print axioms thin_slope_lt_of_exact_bound
end VarianceQuantitativeConcavity
