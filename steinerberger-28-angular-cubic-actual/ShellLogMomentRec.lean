/- SPDX-License-Identifier: MIT -/
import ShellLogKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option warningAsError true
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError

theorem relativeLog_hasDerivAt {u v : ℝ} (hu : 0 < u+1) (hv : 0 < v) :
    HasDerivAt (relativeLog u) (-v⁻¹) v := by
  have hd := (Real.hasDerivAt_log hv.ne').const_sub (Real.log (u+1))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with w hw
  exact Real.log_div hu.ne' (mem_Ioi.mp hw).ne'

theorem relativeLog_moment_rec {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (∫ v in u..(u+1), relativeLog u v ^ (k+1)) =
      (k+1 : ℝ) * (∫ v in u..(u+1), relativeLog u v ^ k)
        - u * relativeLog u u ^ (k+1) := by
  have hU : 0 < u+1 := by linarith
  have hab : u ≤ u+1 := by linarith
  have hpos : ∀ v ∈ [[u, u+1]], 0 < v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    exact hu.trans_le hv.1
  have hc : ContinuousOn (relativeLog u) [[u, u+1]] :=
     fun v hv => (relativeLog_hasDerivAt hU (hpos v hv)).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => v * relativeLog u v ^ (k+1))
    (f' := fun v => relativeLog u v ^ (k+1) - (k+1 : ℝ) * relativeLog u v ^ k)
    (a := u) (b := u+1)
  have hderiv : ∀ v ∈ [[u, u+1]], HasDerivAt (fun v => v * relativeLog u v ^ (k+1))
        (relativeLog u v ^ (k+1) - (k+1 : ℝ) * relativeLog u v ^ k) v := by
    intro v hv
    have hd := (hasDerivAt_id' v).mul ((relativeLog_hasDerivAt hU (hpos v hv)).pow (k+1))
    have he : (id v) * ((↑(k+1) : ℝ) * relativeLog u v ^ (k+1-1) * (-v⁻¹)) + 1 * relativeLog u v ^ (k+1) =
        relativeLog u v ^ (k+1) - (k+1 : ℝ) * relativeLog u v ^ k := by
      simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [(hpos v hv).ne']
      ring
    have hrew : 1 * (relativeLog u v ^ (k+1)) + v * ((↑(k+1) : ℝ) * relativeLog u v ^ (k+1-1) * (-v⁻¹)) =
      relativeLog u v ^ (k+1) - (k+1 : ℝ) * relativeLog u v ^ k := (add_comm _ _).trans he
    change HasDerivAt (fun v => v * relativeLog u v ^ (k+1)) _ v at hd
    rwa [show (relativeLog u ^ (k+1)) v = relativeLog u v ^ (k+1) by rfl, hrew] at hd
  have hh := hFTC hderiv (((hc.pow (k+1)).sub (continuousOn_const.mul (hc.pow k))).intervalIntegrable)
  have hz : relativeLog u (u+1) = 0 := by simp [relativeLog, hU.ne']
  have h1 : IntervalIntegrable (fun v => relativeLog u v ^ (k+1)) volume u (u+1) := (hc.pow (k+1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun v => (k+1 : ℝ) * relativeLog u v ^ k) volume u (u+1) := (continuousOn_const.mul (hc.pow k)).intervalIntegrable
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    hz, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_sub] at hh
  linarith

#print axioms relativeLog_moment_rec
end VarianceRadialError
