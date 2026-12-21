/- SPDX-License-Identifier: MIT -/
import ShellKernelBoundary

set_option warningAsError true
noncomputable section
open Set

namespace VarianceRadialError

def relativeLog (u v : ℝ) : ℝ := Real.log ((u+1)/v)

theorem radius_eq_relativeExp {n : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    radius n v = radius n (u+1) * Real.exp (-relativeLog u v / ((n:ℝ)+1)) := by
  let d : ℝ := (n:ℝ)+1
  have hU : 0 < u+1 := by linarith
  change v^d⁻¹ = (u+1)^d⁻¹ * Real.exp (-relativeLog u v / d)
  rw [Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hU, ← Real.exp_add]
  unfold relativeLog
  rw [Real.log_div hU.ne' hv.ne']
  congr 1
  ring

theorem ratio_exp_eq_inv_cosh (x y : ℝ) :
    2 * Real.exp x * Real.exp y / ((Real.exp x)^2+(Real.exp y)^2) =
      (Real.cosh (x-y))⁻¹ := by
  have hp : 0 < Real.exp (x+y) := Real.exp_pos _
  have hc : 0 < Real.cosh (x-y) := Real.cosh_pos _
  have hden : (Real.exp x)^2 + (Real.exp y)^2 =
      (2 * Real.exp x * Real.exp y) * Real.cosh (x-y) := by
    rw [Real.cosh_eq]
    have h₁ : Real.exp x * Real.exp y * Real.exp (x-y) = (Real.exp x)^2 := by
      rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
      congr 1
      ring
    have h₂ : Real.exp x * Real.exp y * Real.exp (-(x-y)) = (Real.exp y)^2 := by
      rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
      congr 1
      ring
    nlinarith only [h₁,h₂]
  rw [hden]
  field_simp [hc.ne', (Real.exp_pos x).ne', (Real.exp_pos y).ne']

/-- The actual pointwise cubic shell approximation in logarithmic
relative-radius coordinates, valid on the open part of the volume square. -/
theorem shellApprox_eq_relativeLog {n : ℕ} {u v w : ℝ} (hu : 0 ≤ u)
    (hv : 0 < v) (hw : 0 < w) (huv : u ≤ v) :
    let d : ℝ := (n:ℝ)+1
    let x := -relativeLog u v / d
    let y := -relativeLog u w / d
    shellApprox n u (v,w) = radius n (u+1) *
      Real.sqrt ((Real.exp x)^2+(Real.exp y)^2) * cubic d ((Real.cosh (x-y))⁻¹) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let R := radius n (u+1)
  let r := radius n v
  let s := radius n w
  let a := Real.exp (-relativeLog u v / d)
  let b := Real.exp (-relativeLog u w / d)
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hr : r = R*a := radius_eq_relativeExp hu hv
  have hs : s = R*b := radius_eq_relativeExp hu hw
  have hal : 0 ≤ radius n u := Real.rpow_nonneg hu _
  have hsmt : radius n u ≤ r := Real.rpow_le_rpow hu huv (by
    have : 0 ≤ d := by dsimp [d]; positivity
    exact inv_nonneg.mpr this)
  have hmx : max ((radius n u)^2) (r^2+s^2) = r^2+s^2 := by
    apply max_eq_right
    exact (pow_le_pow_left₀ hal hsmt 2).trans (le_add_of_nonneg_right (sq_nonneg s))
  change Real.sqrt (r^2+s^2) * cubic d (2*r*s/max ((radius n u)^2) (r^2+s^2)) =
    R*Real.sqrt (a^2+b^2)*cubic d ((Real.cosh (-relativeLog u v/d - (-relativeLog u w/d)))⁻¹)
  rw [hmx, hr, hs, show (R*a)^2+(R*b)^2 = R^2*(a^2+b^2) by ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have he : 2*(R*a)*(R*b)/(R^2*(a^2+b^2)) = 2*a*b/(a^2+b^2) := by
    have hpos : 0 < a^2+b^2 := by dsimp [a,b]; positivity
    field_simp [hR.ne',hpos.ne']
  rw [he, ratio_exp_eq_inv_cosh]

#print axioms radius_eq_relativeExp
#print axioms shellApprox_eq_relativeLog
end VarianceRadialError
