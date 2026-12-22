/- SPDX-License-Identifier: MIT -/
import ShellCubicLogTaylor
import ShellMeanWindow

set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError
open ShellMeanWindow

/-- The integrated normalized conditional angular approximation in actual shell
volume coordinates, valid for u ≥ 0 including the solid ball. -/
theorem shell_normalized_cubic_integral_taylor {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1, relativeLog u v
    let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
    let P := (∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)) /
      (Real.sqrt 2 * radius n (u+1))
    |P - (1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128))| ≤ 68*t^3 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).mpr (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hMeas : Measurable (relativeLog u) := by unfold relativeLog; fun_prop
  have hL : ∀ v ∈ Ioc u (u+1), 0 ≤ relativeLog u v := by
    intro v hv
    exact relativeLog_nonneg hu ⟨hv.1.le,hv.2⟩
  have hInt : ∀ k : ℕ, k ≤ 3 → IntervalIntegrable (fun v => relativeLog u v ^ k)
      volume u (u+1) := fun k _ => relativeLog_pow_integrable hu k
  have hMom : ∀ k : ℕ, k ≤ 3 →
      0 ≤ (∫ v in u..u+1, relativeLog u v ^ k) ∧
      (∫ v in u..u+1, relativeLog u v ^ k) ≤ (k.factorial : ℝ) :=
    fun k _ => relativeLog_moment_bounds hu k
  have h := normalized_window_cubic_remainder u t ht ht1 (relativeLog u) hMeas hL hInt hMom
  dsimp only at h
  have hab : u ≤ u+1 := by linarith
  have hEq : (∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)) /
      (Real.sqrt 2 * radius n (u+1)) =
      ∫ v in u..u+1, ∫ w in u..u+1, normalizedKernel t (relativeLog u) (v,w) := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun v hv => ?_)
    rw [uIoc_of_le hab] at hv
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun w hw => ?_)
    rw [uIoc_of_le hab] at hw
    exact shellApprox_normalized_eq_product (n := n) hu (hu.trans_lt hv.1) (hu.trans_lt hw.1) hv.1.le
  rw [hEq]
  exact h

#print axioms shell_normalized_cubic_integral_taylor
end VarianceRadialError
