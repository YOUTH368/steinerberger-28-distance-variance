/- SPDX-License-Identifier: MIT -/
import ShellLogKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option warningAsError true
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError

theorem relativeLog_ball_moment (k : ℕ) :
    (∫ v in (0:ℝ)..1, relativeLog 0 v ^ k) = (k.factorial : ℝ) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x)
  have himage : f '' Ioi (0:ℝ) = Ioo (0:ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
    · intro hy
      refine ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), ?_⟩
      simp [f, Real.exp_log hy.1]
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt f (-Real.exp (-x)) (Ioi 0) x := by
    intro x _
    exact ((hasDerivAt_id' x).neg.exp.congr_deriv (by simp)).hasDerivWithinAt
  have hi : InjOn f (Ioi 0) := fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi
    (fun v => relativeLog 0 v ^ k)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himage, h]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, f]
  calc
    _ = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x ^ k := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp [relativeLog, Real.log_inv]
    _ = Real.Gamma ((k:ℝ)+1) := by
      rw [Real.Gamma_eq_integral (by positivity), add_sub_cancel_right]
      simp only [Real.rpow_natCast]
    _ = _ := Real.Gamma_nat_eq_factorial k

#print axioms relativeLog_ball_moment
end VarianceRadialError
