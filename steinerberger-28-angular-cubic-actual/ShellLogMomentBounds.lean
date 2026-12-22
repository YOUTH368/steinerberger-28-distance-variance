/- SPDX-License-Identifier: MIT -/
import ShellLogMomentRec
import ShellLogBallMoments

set_option warningAsError true
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError

private theorem relativeLog_posShell_moment_bounds {u : ℝ} (hu : 0 < u) (k : ℕ) :
    0 ≤ (∫ v in u..(u+1), relativeLog u v ^ k) ∧
      (∫ v in u..(u+1), relativeLog u v ^ k) ≤ (k.factorial : ℝ) := by
  have hab : u ≤ u+1 := by linarith
  have hL : ∀ v ∈ Icc u (u+1), 0 ≤ relativeLog u v := by
    intro v hv
    exact Real.log_nonneg ((one_le_div (hu.trans_le hv.1)).mpr hv.2)
  constructor
  · exact intervalIntegral.integral_nonneg hab (fun v hv => pow_nonneg (hL v hv) k)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [relativeLog_moment_rec hu k, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hz : 0 ≤ u * relativeLog u u ^ (k+1) :=
        mul_nonneg hu.le (pow_nonneg (hL u ⟨le_rfl, hab⟩) _)
      exact (sub_le_self _ hz).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- The logarithmic radial moments are uniformly bounded by those of the solid ball. -/
theorem relativeLog_moment_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ (∫ v in u..(u+1), relativeLog u v ^ k) ∧
      (∫ v in u..(u+1), relativeLog u v ^ k) ≤ (k.factorial : ℝ) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [zero_add, relativeLog_ball_moment]
    exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · exact relativeLog_posShell_moment_bounds h k

#print axioms relativeLog_moment_bounds
end VarianceRadialError
