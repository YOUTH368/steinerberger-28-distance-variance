/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace InwardCapMoment

/-- Exact axial change of variables s=1-ht in a small cap. -/
theorem axialIntegral_scaling {p h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (∫ s : ℝ in (1-h)..1, (1-s^2)^p) =
      h^(p+1) * (∫ t : ℝ in (0:ℝ)..1, (2*t-h*t^2)^p) := by
  let f : ℝ → ℝ := fun s => (1-s^2)^p
  have hsub := intervalIntegral.smul_integral_comp_sub_mul
      (a:=(0:ℝ)) (b:=(1:ℝ)) f h 1
  simp only [mul_one, mul_zero, sub_zero, smul_eq_mul] at hsub
  change h * (∫ t : ℝ in (0:ℝ)..1, (1-(1-h*t)^2)^p) =
    (∫ s : ℝ in (1-h)..1, (1-s^2)^p) at hsub
  rw [←hsub, Real.rpow_add hh, Real.rpow_one]
  have heq : (∫ t : ℝ in (0:ℝ)..1, (1-(1-h*t)^2)^p) =
    (∫ t : ℝ in (0:ℝ)..1, h^p * (2*t-h*t^2)^p) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
    have hts : t^2≤t := by nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr ht'.2)]
    have hprod : h*t^2 ≤ t^2 := mul_le_of_le_one_left (sq_nonneg t) hh1
    have hbase : 0≤2*t-h*t^2 := by linarith [ht'.1]
    change (1-(1-h*t)^2)^p = h^p * (2*t-h*t^2)^p
    rw [show 1-(1-h*t)^2 = h*(2*t-h*t^2) by ring, Real.mul_rpow hh.le hbase]
  rw [heq, intervalIntegral.integral_const_mul]
  ring

end InwardCapMoment
#print axioms InwardCapMoment.axialIntegral_scaling
