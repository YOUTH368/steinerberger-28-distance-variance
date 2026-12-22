/- SPDX-License-Identifier: MIT -/
import ShellActualRadiusVolumeShift

set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
open ShellHighDimScalar

namespace VarianceRadialError

/-- On the root interval the log-parameter displacement coefficient is positive. -/
theorem shiftLimit_pos_of_one_lt_of_lt_three_halves {r : ℝ} (hr₁ : 1 < r)
    (hr₂ : r < 3/2) : 0 < shiftLimit r := by
  have hr : 0 < r := by linarith only [hr₁]
  have hrsq : r^2 < (3/2 : ℝ)^2 :=
    pow_lt_pow_left₀ hr₂ hr.le (by norm_num : (2 : ℕ) ≠ 0)
  have hcurv : 0 < shiftCurvature r := by
    unfold shiftCurvature
    have hL : 0 < 9-4*r^2 := by nlinarith only [hrsq]
    have hrlo : (1 : ℝ)^2 < r^2 :=
      pow_lt_pow_left₀ hr₁ (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
    have hR : 0 < 4*r^2-3 := by nlinarith only [hrlo]
    exact div_pos (mul_pos hL hR) (by positivity)
  have hfrac : 0 < 129/(16*r) := by positivity
  have hinner : r^2+3*r/2-43/8-129/(16*r) < 0 :=
    by linarith only [hrsq,hr₂,hfrac]
  have houter : 0 < 3/2-r := sub_pos.mpr hr₂
  have hslope : shiftSlope r < 0 := mul_neg_of_pos_of_neg houter hinner
  exact div_pos (neg_pos.mpr hslope) hcurv

theorem shiftLimit_pos_of_root {r : ℝ} (hr : 0 < r) (hroot : zcoth r = 3/2) :
    0 < shiftLimit r := by
  apply shiftLimit_pos_of_one_lt_of_lt_three_halves
  · by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show r∈Ioi 0 from hr)
      (show (1:ℝ)∈Ioi 0 by norm_num) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_one_lt) h
  · by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show (3/2:ℝ)∈Ioi 0 by norm_num)
      (show r∈Ioi 0 from hr) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_three_halves_gt) h

/-- Exact minimizing shells eventually have log parameter strictly above its limit. -/
theorem shell_minimizer_log_parameter_eventually_above (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∀ᶠ n in atTop, r < parameter (u n) := by
  have hT := shell_minimizer_log_shift_limit u hr hroot hmin
  have hp := hT.eventually (lt_mem_nhds (shiftLimit_pos_of_root hr hroot))
  filter_upwards [hp] with n hn
  have hnpos : 0 < (n:ℝ)+1 := by positivity
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hnpos).mp hn)

/-- The normalized inner-hole volume parameter approaches its limit from below. -/
theorem shell_minimizer_volume_parameter_eventually_below (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∀ᶠ n in atTop, u n < volumeParameter r := by
  have hT := shell_minimizer_volume_shift_limit u hr hroot hmin
  have hc : 0 < 2*Real.exp (2*r) := by positivity
  have hD : 0 < (Real.exp (2*r)-1)^2 := by
    have he : 1 < Real.exp (2*r) := Real.one_lt_exp_iff.mpr (by positivity)
    exact sq_pos_of_pos (sub_pos.mpr he)
  have hlim : (-(2*Real.exp (2*r))/(Real.exp (2*r)-1)^2)*shiftLimit r < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hD)
      (shiftLimit_pos_of_root hr hroot)
  have hp := hT.eventually (gt_mem_nhds hlim)
  filter_upwards [hp] with n hn
  have hnpos : 0 < (n:ℝ)+1 := by positivity
  by_contra! hge
  exact (not_le_of_gt hn) (mul_nonneg hnpos.le (sub_nonneg.mpr hge))

#print axioms shiftLimit_pos_of_root
#print axioms shell_minimizer_log_parameter_eventually_above
#print axioms shell_minimizer_volume_parameter_eventually_below
end VarianceRadialError
