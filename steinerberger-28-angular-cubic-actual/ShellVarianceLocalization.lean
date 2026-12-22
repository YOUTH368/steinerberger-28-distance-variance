/- SPDX-License-Identifier: MIT -/
import ShellVarianceActualTaylor
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
namespace VarianceRadialError

def actualShellVariance (n : ℕ) (u : ℝ) :=
  pairDistanceVariance (volumeShellMeasure (Space n) u (u+1))

/-- A uniform explicit compactness bound for shells whose variance does not
exceed the ball's variance, in sufficiently large dimension. -/
theorem shell_competitive_log_bound {n : ℕ} (hn : 1440 ≤ n+1) {u : ℝ} (hu : 0 ≤ u)
    (hcmp : actualShellVariance n u ≤ actualShellVariance n 0) :
    Real.log (u+1) ≤ 10 := by
  let d : ℝ := (n:ℝ)+1
  let t : ℝ := 1/d
  let R := radius n (u+1)
  let a := actualShellVariance n u
  let b := actualShellVariance n 0
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  have hn2 : 2 ≤ n := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hdB : (1440:ℝ) ≤ d := by dsimp [d]; exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have htB : t ≤ 1/1440 := by
    dsimp [t]
    exact one_div_le_one_div_of_le (by norm_num) hdB
  have ht12 : t ≤ 1/12 := by linarith only [htB]
  have hsmall : 1440*t^3 ≤ t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right htB (sq_nonneg t)]
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hj1 : 0 ≤ J1 ∧ J1 ≤ 1 := by
    simpa only [J1,pow_one,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hu 1
  have hj2 := (relativeLog_moment_bounds hu 2).1
  have hcoeff : -2 ≤ J2-J1^2-J1+7/16 := by
    change 0 ≤ J2 at hj2
    have h1 : J1^2 ≤ 1 := by nlinarith only [mul_nonneg hj1.1 (sub_nonneg.mpr hj1.2),hj1.2]
    linarith only [hj1.2,h1,hj2]
  have hvar : |a/R^2-(t/2+t^2*(J2-J1^2-J1+7/16))| ≤ 1440*t^3 :=
    shell_normalized_actual_variance_taylor hn2 hu
  have hlo : t/2-3*t^2 ≤ a/R^2 := by
    have he := (abs_le.mp hvar).1
    nlinarith only [he,hsmall,mul_le_mul_of_nonneg_right hcoeff (sq_nonneg t)]
  have hball : |b-(t/2+t^2*(7/16))| ≤ 1440*t^3 := by
    have he := shell_normalized_actual_variance_taylor (n := n) hn2 (u := 0) (by norm_num)
    dsimp only at he
    have h1 := relativeLog_ball_moment 1
    simp only [pow_one,Nat.factorial_one,Nat.cast_one] at h1
    have h2 := relativeLog_ball_moment 2
    norm_num [Nat.factorial_succ] at h2
    have hR1 : radius n ((0:ℝ)+1) = 1 := by simp [radius]
    rw [hR1,one_pow,div_one,zero_add,h1,h2] at he
    change |pairDistanceVariance (volumeShellMeasure (Space n) 0 (0+1)) -
      (t/2+t^2*(7/16))| ≤ 1440*t^3
    rw [zero_add]
    rw [show (2:ℝ)-1^2-1+7/16=7/16 by norm_num] at he
    exact he
  have hbup : b ≤ t/2+2*t^2 := by
    have he := (abs_le.mp hball).2
    nlinarith only [he,hsmall]
  have hcmp' : a ≤ b := hcmp
  have hmul : (t/2-3*t^2)*R^2 ≤ t/2+2*t^2 :=
    ((le_div_iff₀ (sq_pos_of_pos hR)).mp hlo).trans (hcmp'.trans hbup)
  have hbase : t/4 ≤ t/2-3*t^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht12 ht.le]
  have hbasepos : 0 < t/2-3*t^2 := lt_of_lt_of_le (by positivity) hbase
  have hprod : (t/2-3*t^2)*(R^2-1) ≤ 5*t^2 := by nlinarith only [hmul]
  have hRbound : R^2 ≤ 1+20*t := by
    by_contra! h
    have h1 := mul_lt_mul_of_pos_left (show 20*t < R^2-1 by linarith only [h]) hbasepos
    have h2 := mul_le_mul_of_nonneg_right hbase (show 0 ≤ 20*t by positivity)
    nlinarith only [h1,h2,hprod]
  have hexp : R^2 = Real.exp (2*t*Real.log (u+1)) := by
    change ((u+1)^d⁻¹)^2 = _
    rw [← Real.rpow_mul_natCast (show 0 ≤ u+1 by linarith),
      Real.rpow_def_of_pos (show 0 < u+1 by linarith)]
    congr 1
    dsimp [t]
    ring
  rw [hexp] at hRbound
  have he := Real.add_one_le_exp (2*t*Real.log (u+1))
  by_contra! h
  nlinarith only [he,hRbound,mul_pos ht (sub_pos.mpr h)]

#print axioms shell_competitive_log_bound
end VarianceRadialError
