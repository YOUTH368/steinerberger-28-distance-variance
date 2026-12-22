/- SPDX-License-Identifier: MIT -/
import ShellVarianceLocalization
import ShellHighDimCoefficient
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
namespace VarianceRadialError

private theorem scale_taylor {t L c V : ℝ}
    (ht : 0 ≤ t) (htB : t ≤ 1/1440) (hL : 0 ≤ L) (hLB : L ≤ 10)
    (hc : |c| ≤ 3)
    (hV : |V-(t/2+t^2*c)| ≤ 1440*t^3) :
    |Real.exp (2*t*L)*V - (t/2+t^2*(c+L))| ≤ 5000*t^3 := by
  let x := 2*t*L
  let E := Real.exp x
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxB : x ≤ 20*t := by dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left hLB ht]
  have hx1 : x ≤ 1 := by linarith only [htB,hxB]
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp_iff.mpr hx0
  have hrem : |E-1-x| ≤ x^2 := by
    exact Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hx0]; exact hx1)
  have hx2 : x^2 ≤ 400*t^2 := by
    have hh := pow_le_pow_left₀ hx0 hxB 2
    nlinarith only [hh]
  have hx22 : x^2 ≤ x := by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hE3 : E ≤ 3 := by
    have hh := (abs_le.mp hrem).2
    linarith only [hh,hx22,hx1]
  have hEsmall : |E-1| ≤ 40*t := by
    rw [abs_of_nonneg (sub_nonneg.mpr hE1)]
    have hh := (abs_le.mp hrem).2
    linarith only [hh,hx22,hxB]
  change |E*V - (t/2+t^2*(c+L))| ≤ 5000*t^3
  have he : E*V - (t/2+t^2*(c+L)) =
      E*(V-(t/2+t^2*c)) + (E-1-x)*(t/2) + (E-1)*(t^2*c) := by
    dsimp [x]
    ring
  have h1 : |E*(V-(t/2+t^2*c))| ≤ 4320*t^3 := by
    rw [abs_mul,abs_of_pos hE0]
    have hh := mul_le_mul hE3 hV (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    linarith only [hh]
  have h2 : |(E-1-x)*(t/2)| ≤ 200*t^3 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ t/2)]
    have hh := mul_le_mul_of_nonneg_right (hrem.trans hx2) (show 0 ≤ t/2 by positivity)
    linarith only [hh]
  have h3 : |(E-1)*(t^2*c)| ≤ 120*t^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    have hh := mul_le_mul hEsmall
      (mul_le_mul_of_nonneg_left hc (sq_nonneg t))
      (mul_nonneg (sq_nonneg t) (abs_nonneg c)) (show 0 ≤ 40*t by positivity)
    linarith only [hh]
  rw [he]
  calc
    _ ≤ |E*(V-(t/2+t^2*c))+(E-1-x)*(t/2)|+|(E-1)*(t^2*c)| := abs_add_le _ _
    _ ≤ |E*(V-(t/2+t^2*c))|+|(E-1-x)*(t/2)|+|(E-1)*(t^2*c)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by nlinarith only [h1,h2,h3,pow_nonneg ht 3]

theorem shell_unnormalized_variance_taylor_compact {n : ℕ} (hn : 1440 ≤ n+1)
    {u : ℝ} (hu : 0 ≤ u) (hcompact : Real.log (u+1) ≤ 10) :
    let t : ℝ := 1/((n:ℝ)+1)
    |actualShellVariance n u-(t/2+t^2*actualHighDimCoefficient u)| ≤ 5000*t^3 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t : ℝ := 1/d
  let L := Real.log (u+1)
  let R := radius n (u+1)
  let V := actualShellVariance n u / R^2
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  let c := J2-J1^2-J1+7/16
  have hn2 : 2 ≤ n := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have hdB : (1440:ℝ) ≤ d := by dsimp [d]; exact_mod_cast hn
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htB : t ≤ 1/1440 := one_div_le_one_div_of_le (by norm_num) hdB
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hj1 : 0 ≤ J1 ∧ J1 ≤ 1 := by simpa only [J1,pow_one,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hu 1
  have hj2 : 0 ≤ J2 ∧ J2 ≤ 2 := by simpa [J2,Nat.factorial_succ] using relativeLog_moment_bounds hu 2
  have hc : |c| ≤ 3 := by
    rw [abs_le]
    dsimp [c]
    have h1 : J1^2 ≤ 1 := by nlinarith only [mul_nonneg hj1.1 (sub_nonneg.mpr hj1.2), hj1.2]
    constructor <;> nlinarith only [h1,hj1.1,hj1.2,hj2.1,hj2.2,sq_nonneg J1]
  have hV : |V-(t/2+t^2*c)| ≤ 1440*t^3 := shell_normalized_actual_variance_taylor hn2 hu
  have h := scale_taylor ht htB hL hcompact hc hV
  have hexp : R^2 = Real.exp (2*t*L) := by
    change ((u+1)^d⁻¹)^2 = _
    rw [← Real.rpow_mul_natCast (show 0 ≤ u+1 by linarith),
      Real.rpow_def_of_pos (show 0 < u+1 by linarith)]
    congr 1
    dsimp [t,L]
    ring
  rw [← hexp] at h
  have hcancel : R^2*V=actualShellVariance n u := by
    dsimp [V]
    field_simp [hR.ne']
  rw [hcancel] at h
  change |actualShellVariance n u-(t/2+t^2*actualHighDimCoefficient u)| ≤ 5000*t^3
  have hcoef : actualHighDimCoefficient u = c+L := by unfold actualHighDimCoefficient; dsimp [c,L,J1,J2]; ring
  rw [hcoef]
  exact h

#print axioms shell_unnormalized_variance_taylor_compact
end VarianceRadialError
