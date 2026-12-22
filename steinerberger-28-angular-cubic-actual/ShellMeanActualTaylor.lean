/- SPDX-License-Identifier: MIT -/
import ShellMeanActualWindow
import ShellMeanBallCompanion

set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
namespace VarianceRadialError

/-- Uniform normalized mean-distance expansion for all inner volume parameters
u ≥ 0 and dimensions d ≥ 3, including the ball. -/
theorem shell_normalized_actual_mean_taylor {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1, relativeLog u v
    let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
    let μ := volumeShellMeasure (Space n) u (u+1)
    let M := innerSpaceMean μ μ / (Real.sqrt 2 * radius n (u+1))
    |M - (1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128))| ≤ 100*t^3 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let D := d*(d+2)*(d+4)*(d+6)
  let R := radius n (u+1)
  let μ := volumeShellMeasure (Space n) u (u+1)
  let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
  let M := innerSpaceMean μ μ
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  let A := 1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128)
  change |M/(Real.sqrt 2*R)-A| ≤ 100*t^3
  have hd : 0 < d := by dsimp [d]; positivity
  have hd3 : 3 ≤ d := by dsimp [d]; exact_mod_cast (show 3 ≤ n+1 by omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDd : d^4 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hd.le 3, sq_nonneg d]
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hSqrt : 1 ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    have h0 := Real.sqrt_nonneg (2:ℝ)
    nlinarith
  have hs : 0 < Real.sqrt 2 := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht3 : t ≤ 1/3 := by
    dsimp [t]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd3
  have hA : |P/(Real.sqrt 2*R)-A| ≤ 68*t^3 :=
    shell_normalized_cubic_integral_taylor (n := n) hu
  have hB : 0 ≤ P-M ∧ P-M ≤ 105*R/(2*D) :=
    shell_mean_cubic_error_nonneg_inner hn hu
  have hDiff : |P/(Real.sqrt 2*R)-M/(Real.sqrt 2*R)| ≤ 32*t^3 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg hB.1 (by positivity))]
    calc
      _ ≤ (105*R/(2*D))/(Real.sqrt 2*R) := div_le_div_of_nonneg_right hB.2 (by positivity)
      _ = 105/(2*D*Real.sqrt 2) := by field_simp [hR.ne',hs.ne',hD.ne']
      _ ≤ 105/(2*d^4) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hh := mul_le_mul_of_nonneg_left hSqrt hD.le
        nlinarith
      _ = (105/2)*t^4 := by dsimp [t]; field_simp [hd.ne']
      _ ≤ 32*t^3 := by
        have hh := mul_le_mul_of_nonneg_right ht3 (pow_nonneg ht 3)
        nlinarith [pow_nonneg ht 3]
  have he : M/(Real.sqrt 2*R)-A =
      -(P/(Real.sqrt 2*R)-M/(Real.sqrt 2*R))+(P/(Real.sqrt 2*R)-A) := by ring
  rw [he]
  calc
    _ ≤ |-(P/(Real.sqrt 2*R)-M/(Real.sqrt 2*R))|+|P/(Real.sqrt 2*R)-A| := abs_add_le _ _
    _ ≤ 100*t^3 := by rw [abs_neg]; linarith

#print axioms shell_normalized_actual_mean_taylor
end VarianceRadialError
