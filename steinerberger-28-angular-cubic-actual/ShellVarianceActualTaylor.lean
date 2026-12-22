/- SPDX-License-Identifier: MIT -/
import ShellMeanActualTaylor
import ShellNormalizedSecondTaylor
import VarianceSecondAlgebra
set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
namespace VarianceRadialError

private theorem shellApprox_point_le_all {n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    {v w : ℝ} (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) :
    shellApprox n u (v,w) ≤ 2 * radius n (u+1) := by
  let d : ℝ := (n:ℝ)+1
  let r := radius n v
  let s := radius n w
  let R := radius n (u+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg (hu.trans hv.1) _
  have hs : 0 ≤ s := Real.rpow_nonneg (hu.trans hw.1) _
  have hrR : r ≤ R := Real.rpow_le_rpow (hu.trans hv.1) hv.2 (inv_nonneg.mpr hd.le)
  have hsR : s ≤ R := Real.rpow_le_rpow (hu.trans hw.1) hw.2 (inv_nonneg.mpr hd.le)
  have hSR : Real.sqrt (r^2+s^2) ≤ 2*R := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg R, mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hr (hr.trans hrR)),
        mul_nonneg (sub_nonneg.mpr hsR) (add_nonneg hs (hs.trans hsR))]
  have hpoly (B : ℝ) : cubic d B ≤ 1 := by
    unfold cubic
    have h₂ : 0 ≤ B^2/(8*d) := by positivity
    have h₄ : 0 ≤ 15*B^4/(128*(d*(d+2))) := by positivity
    have h₆ : 0 ≤ 315*B^6/(1024*(d*(d+2)*(d+4))) := by positivity
    linarith
  change Real.sqrt (r^2+s^2) * cubic d _ ≤ 2*R
  calc
    _ ≤ Real.sqrt (r^2+s^2) * 1 := mul_le_mul_of_nonneg_left (hpoly _) (Real.sqrt_nonneg _)
    _ ≤ 2*R := by simpa only [mul_one] using hSR

theorem shell_cubic_integral_le_all {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)) ≤ 2*radius n (u+1) := by
  have hle : u ≤ u+1 := by linarith
  have hC (c : ℝ) : (∫ _ in u..u+1, c) = c := by
    rw [intervalIntegral.integral_const]
    simp
  have hcont : Continuous (shellApprox n u) := (continuous_shellApprox_all n).comp
      (by fun_prop : Continuous (fun p : ℝ×ℝ => (u,p)))
  have hfun (v : ℝ) : Continuous (fun t : ℝ => shellApprox n u (v,t)) :=
    hcont.comp (by fun_prop : Continuous (fun t : ℝ => (v,t)))
  rw [← hC (2*radius n (u+1))]
  exact intervalIntegral.integral_mono_on hle
    ((continuous_unitWindow_kernel _ hcont u).intervalIntegrable _ _) intervalIntegrable_const
    (fun v hv => by
      rw [← hC (2*radius n (u+1))]
      exact intervalIntegral.integral_mono_on hle ((hfun v).intervalIntegrable _ _)
        intervalIntegrable_const (fun w hw => shellApprox_point_le_all hu hv hw))

/-- Uniform normalized actual variance expansion of every fixed-volume
shell, including the ball, for dimensions d≥3 and u≥0. -/
theorem shell_normalized_actual_variance_taylor {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1, relativeLog u v
    let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
    let μ := volumeShellMeasure (Space n) u (u+1)
    |pairDistanceVariance μ / (radius n (u+1))^2 -
       (t/2+t^2*(J2-J1^2-J1+7/16))| ≤ 1440*t^3 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t : ℝ := 1/d
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let M := innerSpaceMean μ μ/(Real.sqrt 2*R)
  let Q := (∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hd).mpr hd1
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hs : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hj1 : 0 ≤ J1 ∧ J1 ≤ 1 := by
    simpa only [J1,pow_one,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hu 1
  have hj2 : 0 ≤ J2 ∧ J2 ≤ 2 := by
    simpa [J2,Nat.factorial_succ] using relativeLog_moment_bounds hu 2
  have hmean : |M-(1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128))| ≤ 100*t^3 :=
    shell_normalized_actual_mean_taylor hn hu
  have hM0 : 0 ≤ M := div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hM2 : M ≤ 2 := by
    have hp := (shell_mean_cubic_error_nonneg_inner (n := n) hn hu).1
    have hP := shell_cubic_integral_le_all (n := n) hu
    have hh : innerSpaceMean μ μ ≤ 2*R := by
      change innerSpaceMean (volumeShellMeasure (Space n) u (u+1)) (volumeShellMeasure (Space n) u (u+1)) ≤
        2*radius n (u+1)
      linarith
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hs hR.le]
  have hQ0 := shell_normalized_second_taylor (n := n) hu
  dsimp only at hQ0
  have hQ : |Q-(1-2*t*J1+2*t^2*J2)| ≤ 8*t^3 := by
    have he : 2/d = 2*t := by dsimp [t]; ring
    have hh : 0 ≤ 1-2*t*J1+2*t^2*J2-Q ∧ 1-2*t*J1+2*t^2*J2-Q ≤ 8*t^3 := by
      change 0 ≤ 1-(2/d)*J1+(2/d)^2/2*J2-Q ∧ 1-(2/d)*J1+(2/d)^2/2*J2-Q ≤ (2/d)^3 at hQ0
      rw [he] at hQ0
      constructor <;> nlinarith [hQ0.1,hQ0.2]
    rw [abs_of_nonpos (by linarith [hh.1])]
    linarith [hh.2]
  have hV : pairDistanceVariance μ/R^2 = 2*Q-2*M^2 := by
    unfold pairDistanceVariance Q M
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hR.ne']
  change |pairDistanceVariance μ/R^2-(t/2+t^2*(J2-J1^2-J1+7/16))| ≤ 1440*t^3
  rw [hV]
  exact ShellVarianceSecond.variance_second_error ht ht1 hj1.1 hj1.2 hj2.1 hj2.2 hM0 hM2 hmean hQ

#print axioms shell_cubic_integral_le_all
#print axioms shell_normalized_actual_variance_taylor
end VarianceRadialError
