/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
noncomputable section
namespace ShellVarianceSecond

/-- Algebraic transfer of uniform normalized first and second moment errors.
M represents E||X-Y||/(sqrt(2)R), Q represents E||X-Y||²/(2R²).
The conclusion is conditional on the two moment estimates. -/
theorem variance_second_error {t j1 j2 M Q : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hj1 : 0 ≤ j1) (hj1' : j1 ≤ 1) (hj2 : 0 ≤ j2) (hj2' : j2 ≤ 2)
    (hM : 0 ≤ M) (hM' : M ≤ 2)
    (hmean : |M - (1 - t*(j1+1/8) +
      t^2*(3*j2/4-j1^2/4+j1/8-15/128))| ≤ 100*t^3)
    (hsecond : |Q - (1-2*t*j1+2*t^2*j2)| ≤ 8*t^3) :
    |(2*Q-2*M^2) - (t/2+t^2*(j2-j1^2-j1+7/16))| ≤ 1440*t^3 := by
  let a := j1+1/8
  let b := 3*j2/4-j1^2/4+j1/8-15/128
  let T := 1-t*a+t^2*b
  let U := 1-2*t*a+t^2*(a^2+2*b)
  have ha : |a| ≤ 2 := by dsimp [a]; rw [abs_le]; constructor <;> linarith
  have hb : |b| ≤ 2 := by
    rw [abs_le]
    have h1 : j1^2 ≤ 1 := by nlinarith [mul_nonneg hj1 (sub_nonneg.mpr hj1')]
    dsimp [b]
    constructor <;> nlinarith [sq_nonneg j1]
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hT : |T| ≤ 5 := by
    dsimp [T]
    calc
      _ = |(1:ℝ)+(-t*a)+t^2*b| := by ring_nf
      _ ≤ |(1:ℝ)+(-t*a)| + |t^2*b| := abs_add_le _ _
      _ ≤ |(1:ℝ)| + |-t*a| + |t^2*b| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = 1+t*|a|+t^2*|b| := by
        rw [abs_one,abs_mul,abs_neg,abs_of_nonneg ht,abs_mul,abs_of_nonneg (sq_nonneg t)]
      _ ≤ 5 := by
        have h1 := mul_le_mul ht1 ha (abs_nonneg a) (by norm_num : (0:ℝ) ≤ 1)
        have h2 := mul_le_mul ht2 hb (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 1)
        linarith
  have hmean' : |M-T| ≤ 100*t^3 := hmean
  have hsum : |M+T| ≤ 7 := by
    have h := abs_add_le M T
    rw [abs_of_nonneg hM] at h
    linarith
  have hdiff : |M^2-T^2| ≤ 700*t^3 := by
    rw [show M^2-T^2=(M-T)*(M+T) by ring,abs_mul]
    have h := mul_le_mul hmean' hsum (abs_nonneg _) (by positivity : 0 ≤ 100*t^3)
    linarith
  have hpoly : |T^2-U| ≤ 12*t^3 := by
    rw [show T^2-U= -2*a*b*t^3+b^2*t^4 by dsimp [T,U]; ring]
    have hab : |a*b| ≤ 4 := by
      rw [abs_mul]
      have h := mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0:ℝ) ≤ 2)
      norm_num at h
      exact h
    have hb2 : b^2 ≤ 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
      norm_num at h
      simpa only [sq_abs] using h
    have ht4 : t^4 ≤ t^3 := by nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
    have hp1 : |-2*a*b*t^3| = 2 * |a*b| * t^3 := by
      rw [show -2*a*b=(-2)*(a*b) by ring, abs_mul, abs_mul]
      norm_num [abs_of_nonneg (pow_nonneg ht 3)]
    have hp2 : |b^2*t^4| = b^2*t^4 := abs_of_nonneg (by positivity)
    calc
      _ ≤ |-2*a*b*t^3| + |b^2*t^4| := abs_add_le _ _
      _ = 2 * |a*b| * t^3 + b^2*t^4 := by rw [hp1,hp2]
      _ ≤ 12*t^3 := by
        have h1 := mul_le_mul_of_nonneg_right hab (pow_nonneg ht 3)
        have h2 := mul_le_mul hb2 ht4 (pow_nonneg ht 4) (by norm_num : (0:ℝ) ≤ 4)
        linarith
  have hM2 : |M^2-U| ≤ 712*t^3 := by
    rw [show M^2-U=(M^2-T^2)+(T^2-U) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have he : (2*Q-2*M^2) - (t/2+t^2*(j2-j1^2-j1+7/16)) =
      2*(Q-(1-2*t*j1+2*t^2*j2))-2*(M^2-U) := by
    dsimp [U,a,b]
    ring
  rw [he]
  calc
    _ ≤ |2*(Q-(1-2*t*j1+2*t^2*j2))| + |2*(M^2-U)| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (2*(Q-(1-2*t*j1+2*t^2*j2))) (0:ℝ) (2*(M^2-U))
    _ ≤ 1440*t^3 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      linarith
#print axioms variance_second_error
end ShellVarianceSecond
