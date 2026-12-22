import ShellLogMomentBounds
import ShellSecondMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option warningAsError true
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError
private theorem nonneg_of_deriv {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x ≥ 0, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (by
      intro x hx
      rw [(hd x).deriv]
      exact hg x (interior_subset hx))
  simpa [h0] using hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx

theorem exp_neg_taylor_sq {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1-x+x^2/2-Real.exp (-x) ∧
      1-x+x^2/2-Real.exp (-x) ≤ x^3/6 := by
  have hp : ∀ y, HasDerivAt (fun x : ℝ => 1-x+x^2/2-Real.exp (-x))
      (-1+y+Real.exp (-y)) y := by
    intro y
    convert (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 2).div_const 2)).sub
      ((hasDerivAt_id' y).neg.exp) using 1
    case e'_4 => rfl
    case e'_5 => rfl
    case e'_8 => rfl
    case e'_9 => simp [Pi.neg_apply]
  have hq : ∀ y, HasDerivAt (fun x : ℝ => x^3/6-(1-x+x^2/2-Real.exp (-x)))
      (1-y+y^2/2-Real.exp (-y)) y := by
    intro y
    convert (((hasDerivAt_id' y).pow 3).div_const 6).sub (hp y) using 1
    case e'_4 => rfl
    case e'_5 => rfl
    case e'_8 => rfl
    case e'_9 => simp; ring
  have h1 : ∀ y ≥ 0, 0 ≤ 1-y+y^2/2-Real.exp (-y) := by
    intro y hy
    exact nonneg_of_deriv (by simp) hp (fun z _ => by linarith [Real.add_one_le_exp (-z)]) hy
  exact ⟨h1 x hx, sub_nonneg.mp (nonneg_of_deriv (by simp) hq h1 hx)⟩
#print axioms exp_neg_taylor_sq

theorem relativeLog_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : v ∈ Icc u (u+1)) :
    0 ≤ relativeLog u v := by
  have hv0 := hu.trans hv.1
  rcases hv0.eq_or_lt with h | h
  · subst v
    simp [relativeLog]
  · exact Real.log_nonneg ((one_le_div h).mpr hv.2)

theorem relativeLog_pow_integrable {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    IntervalIntegrable (fun v => relativeLog u v ^ k) volume u (u+1) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [zero_add, relativeLog_ball_moment]
    positivity
  · have hab : u ≤ u+1 := by linarith
    have hc : ContinuousOn (relativeLog u) [[u,u+1]] := by
      intro v hv
      rw [uIcc_of_le hab] at hv
      exact (relativeLog_hasDerivAt (by linarith) (h.trans_le hv.1)).continuousAt.continuousWithinAt
    exact (hc.pow k).intervalIntegrable

theorem relativeLog_exp_integrable {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    IntervalIntegrable (fun v => Real.exp (-t*relativeLog u v)) volume u (u+1) := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun
  · unfold relativeLog
    exact (by fun_prop : Measurable (fun v : ℝ => Real.exp (-t*Real.log ((u+1)/v)))).aestronglyMeasurable
  · rw [uIoc_of_le (by linarith : u ≤ u+1)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_one]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (relativeLog_nonneg hu ⟨hv.1.le,hv.2⟩))

theorem relativeLog_exp_taylor {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    let J1 := ∫ v in u..(u+1), relativeLog u v
    let J2 := ∫ v in u..(u+1), relativeLog u v ^ 2
    let M := ∫ v in u..(u+1), Real.exp (-t*relativeLog u v)
    0 ≤ 1-t*J1+t^2/2*J2-M ∧ 1-t*J1+t^2/2*J2-M ≤ t^3 := by
  dsimp only
  have hab : u ≤ u+1 := by linarith
  have hi1 := relativeLog_pow_integrable hu 1
  simp only [pow_one] at hi1
  have hi2 := relativeLog_pow_integrable hu 2
  have hi3 := relativeLog_pow_integrable hu 3
  have hie := relativeLog_exp_integrable hu ht
  have hif : IntervalIntegrable (fun v => (1-t*relativeLog u v+(t^2/2)*relativeLog u v^2)-Real.exp (-t*relativeLog u v)) volume u (u+1) := ((intervalIntegrable_const.sub (hi1.const_mul t)).add (hi2.const_mul (t^2/2))).sub hie
  have hle := intervalIntegral.integral_mono_on hab hif (hi3.const_mul (t^3/6)) (fun v hv => by
    have he := (exp_neg_taylor_sq (mul_nonneg ht (relativeLog_nonneg hu hv))).2
    ring_nf at he ⊢
    exact he)
  have heq : (∫ v in u..(u+1), (1-t*relativeLog u v+(t^2/2)*relativeLog u v^2)-Real.exp (-t*relativeLog u v)) =
        1-t*(∫ v in u..(u+1), relativeLog u v)+t^2/2*(∫ v in u..(u+1), relativeLog u v^2)-
        (∫ v in u..(u+1), Real.exp (-t*relativeLog u v)) := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub (hi1.const_mul t)).add (hi2.const_mul _)) hie,
      intervalIntegral.integral_add (intervalIntegrable_const.sub (hi1.const_mul t)) (hi2.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const (hi1.const_mul t), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  rw [heq, intervalIntegral.integral_const_mul] at hle
  have hb := (relativeLog_moment_bounds hu 3).2
  norm_num at hb
  constructor
  · rw [← heq]
    apply intervalIntegral.integral_nonneg hab
    intro v hv
    have he := (exp_neg_taylor_sq (mul_nonneg ht (relativeLog_nonneg hu hv))).1
    ring_nf at he ⊢
    exact he
  · exact hle.trans (by nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ t^3/6 by positivity)])
#print axioms relativeLog_exp_taylor

/-- The exponential radial moment is the evaluated second-distance expression when t=2/d. -/
theorem relativeLog_exp_integral_eq_rpow {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    (∫ v in u..(u+1), Real.exp (-t*relativeLog u v)) =
      (((u+1)^(1+t)-u^(1+t))/(1+t))/(u+1)^t := by
  have hU : 0 < u+1 := by linarith
  have hab : u ≤ u+1 := by linarith
  calc
    _ = ∫ v in u..(u+1), v^t/(u+1)^t := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro v hv
      have hvp : 0 < v := hu.trans_lt hv.1
      change Real.exp (-t*relativeLog u v) = v^t/(u+1)^t
      unfold relativeLog
      rw [Real.log_div hU.ne' hvp.ne', Real.rpow_def_of_pos hvp,
        Real.rpow_def_of_pos hU, ← Real.exp_sub]
      congr 1
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_rpow (Or.inl (show -1<t by linarith))]
      rw [add_comm t 1]

#print axioms relativeLog_exp_integral_eq_rpow

open Metric VarianceCut DistanceVariancePolar VarianceSphereHeight

theorem shell_normalized_second_taylor {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := (n:ℝ)+1
    let t : ℝ := 2/d
    let J1 := ∫ v in u..(u+1), relativeLog u v
    let J2 := ∫ v in u..(u+1), relativeLog u v ^ 2
    let μ := volumeShellMeasure (Space n) u (u+1)
    let S := (∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2)
    0 ≤ 1-t*J1+t^2/2*J2-S ∧ 1-t*J1+t^2/2*J2-S ≤ t^3 := by
  dsimp only
  have hd : 0 < ((n:ℝ)+1) := by positivity
  have hU : 0 < u+1 := by linarith
  have ht : 0 ≤ 2/((n:ℝ)+1) := by positivity
  have h := relativeLog_exp_taylor hu ht
  dsimp only at h
  rw [relativeLog_exp_integral_eq_rpow hu ht] at h
  rw [shell_pair_second_moment (n := n) hu]
  have hR : (radius n (u+1))^2 = (u+1)^(2/((n:ℝ)+1)) := by
    change ((u+1)^(((n:ℝ)+1)⁻¹))^2 = _
    rw [← Real.rpow_mul_natCast hU.le]
    congr 1
    push_cast
    ring
  rw [hR]
  have hden : (u+1)^(2/((n:ℝ)+1)) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
  rw [show 2 * (((u + 1) ^ (1 + 2 / ((n:ℝ)+1)) - u ^ (1 + 2 / ((n:ℝ)+1))) /
        (1 + 2 / ((n:ℝ)+1))) / (2 * (u+1)^(2/((n:ℝ)+1))) =
        (((u + 1) ^ (1 + 2 / ((n:ℝ)+1)) - u ^ (1 + 2 / ((n:ℝ)+1))) /
        (1 + 2 / ((n:ℝ)+1))) / (u+1)^(2/((n:ℝ)+1)) by field_simp]
  exact h
#print axioms shell_normalized_second_taylor
end VarianceRadialError
