/- SPDX-License-Identifier: MIT -/
import ShellLogKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option warningAsError true
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError

/-- First moment of the relative logarithmic radius in the unit-width
volume window. The endpoint at zero is excluded by the interval integral. -/
theorem relativeLog_firstMoment {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in u..(u+1), relativeLog u v) =
      1 + u * (Real.log u - Real.log (u+1)) := by
  have hU : 0 < u+1 := by linarith
  calc
    _ = ∫ v in u..(u+1), Real.log (u+1) - Real.log v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (show u ≤ u+1 by linarith)] at hv
      by_cases hv0 : v = 0
      · subst v
        have hu0 : u = 0 := le_antisymm hv.1 hu
        subst u
        simp [relativeLog]
      · exact Real.log_div hU.ne' hv0
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, integral_log]
      simp only [smul_eq_mul]
      ring

#print axioms relativeLog_firstMoment
end VarianceRadialError
