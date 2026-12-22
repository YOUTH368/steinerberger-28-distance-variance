/- SPDX-License-Identifier: MIT -/
import ShellActualRadiusVolumeShift

set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
open ShellHighDimScalar

namespace VarianceRadialError

theorem zcoth_seven_fifths_gt : (3/2 : ℝ) < zcoth (7/5) := by
  let e := Real.exp (7/5)
  have he : 0 < e := Real.exp_pos _
  have hE3 : Real.exp (3:ℝ) < 27 := by
    rw [show (3:ℝ)=1+1+1 by norm_num, Real.exp_add, Real.exp_add]
    have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
      (by norm_num : (3:ℕ)≠0)
    norm_num [pow_succ] at h ⊢
    exact h
  have hE : e^2 < 29 := by
    rw [pow_two, ← Real.exp_add]
    have hc : Real.exp ((7:ℝ)/5+7/5) < Real.exp 3 :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact hc.trans (hE3.trans (by norm_num))
  unfold zcoth
  rw [lt_div_iff₀ (Real.sinh_pos_iff.mpr (by norm_num)), Real.cosh_eq, Real.sinh_eq,
    Real.exp_neg]
  change (3/2 : ℝ)*((e-e⁻¹)/2)<(7/5 : ℝ)*((e+e⁻¹)/2)
  rw [← mul_lt_mul_iff_right₀ he]
  field_simp [he.ne']
  nlinarith only [hE]

theorem shiftLimit_gt_sq_of_root {r : ℝ} (hr : 0 < r) (hroot : zcoth r = 3/2) :
    r^2 < shiftLimit r := by
  have hr₁ : 1 < r := by
    by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show r∈Ioi 0 from hr)
      (show (1:ℝ)∈Ioi 0 by norm_num) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_one_lt) h
  have hr₂ : r < 7/5 := by
    by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show (7/5:ℝ)∈Ioi 0 by norm_num)
      (show r∈Ioi 0 from hr) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_seven_fifths_gt) h
  have hrsq : r^2 < (7/5 : ℝ)^2 :=
    pow_lt_pow_left₀ hr₂ hr.le (by norm_num : (2 : ℕ) ≠ 0)
  have hrcube : r^3 < (7/5 : ℝ)^3 :=
    pow_lt_pow_left₀ hr₂ hr.le (by norm_num : (3 : ℕ) ≠ 0)
  have hinv : 129/(8*(7/5 : ℝ)) < 129/(8*r) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith only [hr₂])
  have hdelta : 0 < 61/4+129/(8*r)-8*r^2-4*r^3 := by
    linarith only [hrsq,hrcube,hinv]
  have hrlo : (1 : ℝ)^2 < r^2 :=
    pow_lt_pow_left₀ hr₁ (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
  have hcurv : 0 < shiftCurvature r := by
    unfold shiftCurvature
    have hL : 0 < 9-4*r^2 := by nlinarith only [hrsq]
    have hR : 0 < 4*r^2-3 := by nlinarith only [hrlo]
    exact div_pos (mul_pos hL hR) (by positivity)
  have heq : -shiftSlope r-r^2*shiftCurvature r =
      (3/2-r)/2 * (61/4+129/(8*r)-8*r^2-4*r^3) := by
    unfold shiftSlope shiftCurvature
    field_simp [hr.ne']
    ring
  have hp : 0 < -shiftSlope r-r^2*shiftCurvature r := by
    rw [heq]
    exact mul_pos (by linarith only [hr₂]) hdelta
  unfold shiftLimit
  exact (lt_div_iff₀ hcurv).mpr (sub_pos.mp hp)

/-- The second-order correction to the first-order radius-ratio prediction is negative. -/
theorem shell_minimizer_radius_ratio_eventually_below_first_order (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∀ᶠ n in atTop, radius n (u n)/radius n (u n+1) < 1-2*r/((n:ℝ)+1) := by
  have hlim : 2*r^2-2*shiftLimit r < 0 := by
    linarith only [shiftLimit_gt_sq_of_root hr hroot]
  have hT := shell_minimizer_radius_ratio_second_limit u hr hroot hmin
  have h := hT.eventually (gt_mem_nhds hlim)
  filter_upwards [h] with n hn
  by_contra! hge
  exact (not_le_of_gt hn) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hge))

#print axioms zcoth_seven_fifths_gt
#print axioms shiftLimit_gt_sq_of_root
#print axioms shell_minimizer_radius_ratio_eventually_below_first_order
end VarianceRadialError
