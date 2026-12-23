/- SPDX-License-Identifier: MIT -/
import ShellFourthRootInterval
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace ShellHighDimScalar

/-- A rational enclosure of the logarithmic term in each explicit
coefficient, certified by Taylor bounds for the exponential. -/
theorem root_log_interval {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    (1208/1000:ℝ)<Real.log (2*Real.sinh r) ∧ Real.log (2*Real.sinh r)<121/100 := by
  obtain ⟨hl,hu⟩ := zcoth_root_interval hr hroot
  have h₀ := Real.sum_le_exp_of_nonneg (x:=(6439/10000:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₀
  have hlo : (190386/100000:ℝ) ≤ Real.exp (r/2) :=
    (show (190386/100000:ℝ)≤Real.exp (6439/10000) by linarith).trans
      (Real.exp_le_exp.mpr (by linarith))
  have h₁ := Real.exp_bound' (x:=(12879/20000:ℝ)) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₁
  have hhi : Real.exp (r/2) ≤ (190402/100000:ℝ) :=
    (Real.exp_le_exp.mpr (show r/2≤12879/20000 by linarith)).trans (by linarith)
  have hE : Real.exp r=Real.exp (r/2)^2 := by
    rw [pow_two,←Real.exp_add]; congr 1; ring
  have hL : (190386/100000:ℝ)^2 ≤ Real.exp r := by
    rw [hE]
    exact pow_le_pow_left₀ (by norm_num) hlo 2
  have hU : Real.exp r≤(190402/100000:ℝ)^2 := by
    rw [hE]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hhi 2
  have hLinv : 1/Real.exp r≤1/(190386/100000:ℝ)^2 :=
    one_div_le_one_div_of_le (by norm_num) hL
  have hUinv : 1/(190402/100000:ℝ)^2≤1/Real.exp r :=
    one_div_le_one_div_of_le (Real.exp_pos _) hU
  have hS : 2*Real.sinh r=Real.exp r-1/Real.exp r := by
    rw [Real.sinh_eq,Real.exp_neg,one_div]; ring
  have hSlo : (3348/1000:ℝ)≤2*Real.sinh r := by
    rw [hS]
    norm_num at hL hLinv
    simp only [one_div]

    linarith
  have hShi : 2*Real.sinh r≤(335/100:ℝ) := by
    rw [hS]
    norm_num at hU hUinv
    simp only [one_div]

    linarith
  have h₂ := Real.exp_bound' (x:=(604/1000:ℝ)) (by norm_num) (by norm_num) (n:=8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
  have hElo : Real.exp (1208/1000:ℝ)<3348/1000 := by
    have hh : Real.exp (604/1000:ℝ)≤182945/100000 := by linarith
    have h := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
    rw [pow_two,←Real.exp_add] at h
    norm_num at h
    linarith
  have h₃ := Real.sum_le_exp_of_nonneg (x:=(121/200:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₃
  have hEhi : (335/100:ℝ)<Real.exp (121/100) := by
    have hh : (18312/10000:ℝ)≤Real.exp (121/200) := by linarith
    have h := pow_le_pow_left₀ (show (0:ℝ)≤18312/10000 by norm_num) hh 2
    rw [show Real.exp (121/200:ℝ)^2=Real.exp (121/100) by
      rw [pow_two,←Real.exp_add]; congr 1; norm_num] at h
    norm_num at h
    linarith
  have hs : 0<2*Real.sinh r := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hr)
  constructor
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log hs]
    exact hElo.trans_le hSlo
  · apply Real.exp_lt_exp.mp
    rw [Real.exp_log hs]
    exact hShi.trans_lt hEhi

#print axioms root_log_interval
end ShellHighDimScalar
