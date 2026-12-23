/- SPDX-License-Identifier: MIT -/
import ShellFourthRootScalar
import ExpNegQuarticIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace ShellFourthRootScalar

theorem rootLog_ball_moment (k : ℕ) :
    (∫ v in (0:ℝ)..1, rootLog 0 v ^ k) = (k.factorial : ℝ) := by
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
    (fun v => rootLog 0 v ^ k)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himage, h]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, f]
  calc
    _ = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x ^ k := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp [rootLog, Real.log_inv]
    _ = Real.Gamma ((k:ℝ)+1) := by
      rw [Real.Gamma_eq_integral (by positivity), add_sub_cancel_right]
      simp only [Real.rpow_natCast]
    _ = _ := Real.Gamma_nat_eq_factorial k

private theorem rootLog_posShell_moment_bounds {u : ℝ} (hu : 0 < u) (k : ℕ) :
    0 ≤ (∫ v in u..(u+1), rootLog u v ^ k) ∧
      (∫ v in u..(u+1), rootLog u v ^ k) ≤ (k.factorial : ℝ) := by
  have hab : u ≤ u+1 := by linarith
  have hL : ∀ v ∈ Icc u (u+1), 0 ≤ rootLog u v := by
    intro v hv
    exact Real.log_nonneg ((one_le_div (hu.trans_le hv.1)).mpr hv.2)
  constructor
  · exact intervalIntegral.integral_nonneg hab (fun v hv => pow_nonneg (hL v hv) k)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [rootLog_moment_rec hu k, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hz : 0 ≤ u * rootLog u u ^ (k+1) :=
        mul_nonneg hu.le (pow_nonneg (hL u ⟨le_rfl, hab⟩) _)
      exact (sub_le_self _ hz).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- The logarithmic radial moments are uniformly bounded by those of the solid ball. -/
theorem rootLog_moment_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ (∫ v in u..(u+1), rootLog u v ^ k) ∧
      (∫ v in u..(u+1), rootLog u v ^ k) ≤ (k.factorial : ℝ) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [zero_add, rootLog_ball_moment]
    exact ⟨Nat.cast_nonneg _, le_rfl⟩
  · exact rootLog_posShell_moment_bounds h k

theorem rootLog_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : v ∈ Icc u (u+1)) :
    0 ≤ rootLog u v := by
  have hv0 := hu.trans hv.1
  rcases hv0.eq_or_lt with h | h
  · subst v
    simp [rootLog]
  · exact Real.log_nonneg ((one_le_div h).mpr hv.2)

theorem rootLog_pow_integrable {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    IntervalIntegrable (fun v => rootLog u v ^ k) volume u (u+1) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [zero_add, rootLog_ball_moment]
    positivity
  · have hab : u ≤ u+1 := by linarith
    have hc : ContinuousOn (rootLog u) [[u,u+1]] := by
      intro v hv
      rw [uIcc_of_le hab] at hv
      exact (rootLog_hasDerivAt (by linarith) (h.trans_le hv.1)).continuousAt.continuousWithinAt
    exact (hc.pow k).intervalIntegrable

/-- The exponential radial moment is the evaluated second-distance expression when t=2/d. -/
theorem rootLog_exp_integral_eq_rpow {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (∫ v in u..(u+1), Real.exp (-t*rootLog u v)) =
      (((u+1)^(1+t)-u^(1+t))/(1+t))/(u+1)^t := by
  have hU : 0 < u+1 := by linarith
  have hab : u ≤ u+1 := by linarith
  calc
    _ = ∫ v in u..(u+1), v^t/(u+1)^t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro v hv
      have hvp : 0 < v := hu.trans_lt hv.1
      change Real.exp (-t*rootLog u v) = v^t/(u+1)^t
      unfold rootLog
      rw [Real.log_div hU.ne' hvp.ne', Real.rpow_def_of_pos hvp,
        Real.rpow_def_of_pos hU, ← Real.exp_sub]
      congr 1
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (show -1<t by linarith))]
      rw [add_comm t 1]


/-- Scalar radial expression of the normalized second distance moment,
through fourth order, uniformly in the nonnegative inner-volume parameter.
No geometric distance identity is asserted in this module. -/
theorem scalar_radial_second_fourth_taylor_all (u t : ℝ)
    (hu : 0≤u) (ht : 0≤t) :
    let J1 := ∫ v in u..u+1, rootLog u v
    let J2 := ∫ v in u..u+1, rootLog u v^2
    let J3 := ∫ v in u..u+1, rootLog u v^3
    let J4 := ∫ v in u..u+1, rootLog u v^4
    |(∫ v in u..u+1, Real.exp (-(2*(t*rootLog u v))))-
      (1-2*t*J1+2*t^2*J2-(4/3)*t^3*J3+(2/3)*t^4*J4)|≤32*t^5 := by
  dsimp only
  have hLm : Measurable (rootLog u) := by unfold rootLog; fun_prop
  have hJ5 : (∫ v in u..u+1,rootLog u v^5)≤120 := by
    have h := (rootLog_moment_bounds hu 5).2
    norm_num [Nat.factorial] at h
    exact h
  exact VarianceRadialError.exp_neg_quartic_integral_global u t ht (rootLog u) hLm
    (fun _ hv=>rootLog_nonneg hu hv) (rootLog_pow_integrable hu) hJ5

#print axioms rootLog_ball_moment
#print axioms rootLog_moment_bounds
#print axioms rootLog_pow_integrable
#print axioms rootLog_exp_integral_eq_rpow
#print axioms scalar_radial_second_fourth_taylor_all
end ShellFourthRootScalar
