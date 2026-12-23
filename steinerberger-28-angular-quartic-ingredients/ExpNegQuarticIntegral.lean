/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError
private theorem nonneg_of_derivOn_nonneg {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x ≥ 0, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      rw [(hd x).deriv]
      exact hg x (interior_subset hx))
  simpa [h0] using hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx

private theorem exp_neg_taylor_sq_for_quartic {x : ℝ} (hx : 0 ≤ x) :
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
    exact nonneg_of_derivOn_nonneg (by simp) hp (fun z _ => by linarith [Real.add_one_le_exp (-z)]) hy
  exact ⟨h1 x hx, sub_nonneg.mp (nonneg_of_derivOn_nonneg (by simp) hq h1 hx)⟩

private def expNegCubicError (x : ℝ) : ℝ := Real.exp (-x)-(1-x+x^2/2-x^3/6)

private def expNegQuarticError (x : ℝ) : ℝ := x^4/24-expNegCubicError x

private theorem expNegCubicError_deriv (y : ℝ) :
    HasDerivAt expNegCubicError (1-y+y^2/2-Real.exp (-y)) y := by
  let hId := hasDerivAt_id' y
  have hQ := ((((hasDerivAt_const y (1:ℝ)).sub hId).add
      ((hId.pow 2).div_const 2)).sub ((hId.pow 3).div_const 6))
  convert hId.neg.exp.sub hQ using 1
  case e'_4 => rfl
  case e'_5 => rfl
  case e'_8 => rfl
  case e'_9 => simp [Pi.neg_apply]; ring

private theorem expNegQuarticError_deriv (y : ℝ) :
    HasDerivAt expNegQuarticError (expNegCubicError y) y := by
  have h := (((hasDerivAt_id' y).pow 4).div_const 24).sub (expNegCubicError_deriv y)
  convert h using 1
  case e'_4 => rfl
  case e'_5 => rfl
  case e'_8 => rfl
  case e'_9 => simp [expNegCubicError]; ring

/-- Sharp one-sided global quartic Taylor remainder for the negative exponential. -/
theorem exp_neg_quartic_taylor_global {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1-x+x^2/2-x^3/6+x^4/24-Real.exp (-x) ∧
      1-x+x^2/2-x^3/6+x^4/24-Real.exp (-x) ≤ x^5/120 := by
  have hC (z : ℝ) (hz : 0≤z) : 0≤expNegCubicError z :=
    nonneg_of_derivOn_nonneg (by simp [expNegCubicError]) expNegCubicError_deriv
      (fun w hw => (exp_neg_taylor_sq_for_quartic hw).1) hz
  have hD : 0≤expNegQuarticError x :=
    nonneg_of_derivOn_nonneg (by simp [expNegQuarticError,expNegCubicError])
      expNegQuarticError_deriv hC hx
  have hUpperDeriv (y : ℝ) :
      HasDerivAt (fun z : ℝ => z^5/120-expNegQuarticError z) (expNegQuarticError y) y := by
    convert (((hasDerivAt_id' y).pow 5).div_const 120).sub (expNegQuarticError_deriv y) using 1
    case e'_4 => rfl
    case e'_5 => rfl
    case e'_8 => rfl
    case e'_9 => simp [expNegQuarticError]; ring
  have hDsub : 0≤x^5/120-expNegQuarticError x :=
    nonneg_of_derivOn_nonneg (by simp [expNegQuarticError,expNegCubicError]) hUpperDeriv
      (fun z hz => nonneg_of_derivOn_nonneg (by simp [expNegQuarticError,expNegCubicError])
        expNegQuarticError_deriv hC hz) hx
  unfold expNegQuarticError expNegCubicError at hD hDsub
  constructor <;> linarith only [hD,hDsub]


theorem exp_neg_quartic_integral_global (u t : ℝ) (ht : 0≤t)
    (L : ℝ→ℝ) (hLm : Measurable L) (hL0 : ∀ v∈Icc u (u+1), 0≤L v)
    (hIp : ∀ k:ℕ, IntervalIntegrable (fun v => L v ^ k) volume u (u+1))
    (h5 : (∫ v in u..u+1,L v^5)≤120) :
    |(∫ v in u..u+1,Real.exp (-(2*(t*L v))))-
      (1-2*t*(∫ v in u..u+1,L v)+2*t^2*(∫ v in u..u+1,L v^2)-
       (4/3)*t^3*(∫ v in u..u+1,L v^3)+(2/3)*t^4*(∫ v in u..u+1,L v^4))| ≤ 32*t^5 := by
  let P (v : ℝ) := 1-2*t*L v+2*t^2*L v^2-(4/3)*t^3*L v^3+(2/3)*t^4*L v^4
  let E (v : ℝ) := Real.exp (-(2*(t*L v)))
  let G (v : ℝ) := (32/120)*t^5*L v^5
  have hab : u ≤ u+1 := by linarith
  have hi1 : IntervalIntegrable L volume u (u+1) := by
    simpa only [pow_one] using hIp 1
  have hi2 := hIp 2
  have hi3 := hIp 3
  have hi4 := hIp 4
  have hi5 := hIp 5
  have hiE : IntervalIntegrable E volume u (u+1) := by
    apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun
    · exact (by unfold E; fun_prop : Measurable E).aestronglyMeasurable
    · rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hvL := hL0 v ⟨hv.1.le,hv.2⟩
      change ‖Real.exp (-(2*(t*L v)))‖ ≤ ‖(1:ℝ)‖
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hiP₁ := (intervalIntegrable_const (c:=(1:ℝ))).sub (hi1.const_mul (2*t))
  have hiP₂ := hiP₁.add (hi2.const_mul (2*t^2))
  have hiP₃ := hiP₂.sub (hi3.const_mul ((4/3)*t^3))
  have hiP₄ := hiP₃.add (hi4.const_mul ((2/3)*t^4))
  have hiP : IntervalIntegrable P volume u (u+1) := hiP₄
  have hP : (∫ v in u..u+1, P v) =
      1-2*t*(∫ v in u..u+1,L v)+2*t^2*(∫ v in u..u+1,L v^2)-
      (4/3)*t^3*(∫ v in u..u+1,L v^3)+(2/3)*t^4*(∫ v in u..u+1,L v^4) := by
    unfold P
    rw [intervalIntegral.integral_add hiP₃ (hi4.const_mul ((2/3)*t^4)),
      intervalIntegral.integral_sub hiP₂ (hi3.const_mul ((4/3)*t^3)),
      intervalIntegral.integral_add hiP₁ (hi2.const_mul (2*t^2)),
      intervalIntegral.integral_sub intervalIntegrable_const (hi1.const_mul (2*t)),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [show u+1-u=1 by ring,smul_eq_mul,one_mul]
  have hPoint (v : ℝ) (hv : v∈Icc u (u+1)) : 0≤P v-E v ∧ P v-E v≤G v := by
    have hL : 0≤L v := hL0 v hv
    have h := exp_neg_quartic_taylor_global (x:=2*(t*L v)) (by positivity)
    have hr : 1-2*(t*L v)+(2*(t*L v))^2/2-(2*(t*L v))^3/6+(2*(t*L v))^4/24 = P v := by
      unfold P
      ring
    rw [hr] at h
    have hG : (2*(t*L v))^5/120 = G v := by unfold G; ring
    rw [hG] at h
    exact h
  have h0 : 0≤∫ v in u..u+1,P v-E v :=
    intervalIntegral.integral_nonneg hab (fun v hv => (hPoint v hv).1)
  have hle := intervalIntegral.integral_mono_on hab (hiP.sub hiE) (hi5.const_mul ((32/120)*t^5))
    (fun v hv => (hPoint v hv).2)
  have hG : (∫ v in u..u+1,G v) ≤ 32*t^5 := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_right h5 (show 0≤(32/120)*t^5 by positivity)]
  have hSub := intervalIntegral.integral_sub hiP hiE
  rw [hSub] at h0 hle
  change |(∫ v in u..u+1, E v)-_| ≤ _
  rw [←hP,abs_sub_comm,abs_of_nonneg h0]
  exact hle.trans hG


#print axioms exp_neg_quartic_taylor_global
#print axioms exp_neg_quartic_integral_global
end VarianceRadialError
