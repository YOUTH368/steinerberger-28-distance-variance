/- SPDX-License-Identifier: MIT -/
import ShellHighDimScalar
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set
namespace ShellHighDimScalar

private theorem exp_lo :
    (190386/100000:ℝ) ≤ Real.exp (6439/10000) := by
  have h := Real.sum_le_exp_of_nonneg (x:=(6439/10000:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_hi :
    Real.exp (12879/20000:ℝ) ≤ 190402/100000 := by
  have h := Real.exp_bound' (x:=(12879/20000:ℝ)) (by norm_num) (by norm_num)
    (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem zcoth_lo : zcoth (6439/5000) < (3/2:ℝ) := by
  let r : ℝ := 6439/5000
  have he : 0<Real.exp r := Real.exp_pos _
  have hs : 0<Real.sinh r := Real.sinh_pos_iff.mpr (by norm_num [r])
  have hE : (190386/100000:ℝ)^4 ≤ Real.exp r^2 := by
    have h := pow_le_pow_left₀ (show 0≤(190386/100000:ℝ) by norm_num) exp_lo 4
    rw [show Real.exp r=Real.exp (6439/10000)^2 by
      rw [pow_two,←Real.exp_add]; congr 1; norm_num [r]]
    simpa only [←pow_mul] using h
  have hN : (3+2*r) < (3-2*r)*Real.exp r^2 := by
    have h := mul_le_mul_of_nonneg_left hE (show 0≤3-2*r by norm_num [r])
    norm_num [r] at h ⊢
    linarith
  change zcoth r < _
  unfold zcoth
  apply (div_lt_iff₀ hs).mpr
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  field_simp [he.ne']
  nlinarith only [hN]

private theorem zcoth_hi : (3/2:ℝ) < zcoth (12879/10000) := by
  let r : ℝ := 12879/10000
  have he : 0<Real.exp r := Real.exp_pos _
  have hs : 0<Real.sinh r := Real.sinh_pos_iff.mpr (by norm_num [r])
  have hE : Real.exp r^2 ≤ (190402/100000:ℝ)^4 := by
    have h := pow_le_pow_left₀ (Real.exp_pos (12879/20000)).le exp_hi 4
    rw [show Real.exp r=Real.exp (12879/20000)^2 by
      rw [pow_two,←Real.exp_add]; congr 1; norm_num [r]]
    simpa only [←pow_mul] using h
  have hN : (3-2*r)*Real.exp r^2 < 3+2*r := by
    have h := mul_le_mul_of_nonneg_left hE (show 0≤3-2*r by norm_num [r])
    norm_num [r] at h ⊢
    linarith
  change _ < zcoth r
  unfold zcoth
  apply (lt_div_iff₀ hs).mpr
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  field_simp [he.ne']
  nlinarith only [hN]

/-- Rigorous rational enclosure of the unique positive critical root. -/
theorem zcoth_root_interval {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    (6439/5000:ℝ)<r ∧ r<(12879/10000:ℝ) := by
  constructor
  · by_contra! h
    have h' := zcoth_strictMono.monotoneOn hr (show (6439/5000:ℝ)∈Ioi 0 by norm_num) h
    rw [hroot] at h'
    exact (not_le_of_gt zcoth_lo) h'
  · by_contra! h
    have h' := zcoth_strictMono.monotoneOn (show (12879/10000:ℝ)∈Ioi 0 by norm_num) hr h
    rw [hroot] at h'
    exact (not_le_of_gt zcoth_hi) h'

#print axioms zcoth_root_interval
end ShellHighDimScalar
