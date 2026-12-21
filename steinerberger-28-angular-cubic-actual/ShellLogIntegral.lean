/- SPDX-License-Identifier: MIT -/
import ShellLogKernel
import ShellBallCompanion

set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

def relativeCubic (n : ℕ) (u v w : ℝ) : ℝ :=
  let d : ℝ := (n:ℝ)+1
  let x := -relativeLog u v / d
  let y := -relativeLog u w / d
  Real.sqrt ((Real.exp x)^2+(Real.exp y)^2) * cubic d ((Real.cosh (x-y))⁻¹)

theorem shell_cubic_integral_relativeLog {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)) =
      radius n (u+1) * ∫ v in u..u+1, ∫ w in u..u+1, relativeCubic n u v w := by
  have hle : u ≤ u+1 := by linarith
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun v hv => ?_)
  rw [uIoc_of_le hle] at hv
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun w hw => ?_)
  rw [uIoc_of_le hle] at hw
  have h := shellApprox_eq_relativeLog (n := n) hu (hu.trans_lt hv.1) (hu.trans_lt hw.1) hv.1.le
  unfold relativeCubic
  dsimp only at h ⊢
  rw [h, mul_assoc]

/-- Logarithmic representation of the approximation for the actual variance,
with the exact second moment and explicit one-sided remainder. -/
theorem shell_variance_relativeLog_error {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := (n:ℝ)+1
    let R := radius n (u+1)
    let μ := volumeShellMeasure (Space n) u (u+1)
    let P := R * ∫ v in u..u+1, ∫ w in u..u+1, relativeCubic n u v w
    let A := 2 * (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d)) - P^2
    0 ≤ pairDistanceVariance μ - A ∧
      pairDistanceVariance μ - A ≤ 210 * R^2 / (d*(d+2)*(d+4)*(d+6)) := by
  have h := shell_variance_cubic_error_nonneg_inner hn hu
  dsimp only at h ⊢
  simp only [shell_cubic_integral_relativeLog (n := n) hu] at h
  exact h

#print axioms shell_cubic_integral_relativeLog
#print axioms shell_variance_relativeLog_error
end VarianceRadialError
