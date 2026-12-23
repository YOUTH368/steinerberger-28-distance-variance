/- SPDX-License-Identifier: MIT -/
import ShellNormalizedSecondTaylor
import ExpNegQuarticIntegral
set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped Interval
open VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

/-- Actual squared-distance normalized fourth Taylor expansion. The
ball u=0 is included; no upper bound on u is required. -/
theorem shell_normalized_actual_second_fourth_taylor_all {n : ℕ} {u : ℝ}
    (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1, relativeLog u v
    let J2 := ∫ v in u..u+1, relativeLog u v^2
    let J3 := ∫ v in u..u+1, relativeLog u v^3
    let J4 := ∫ v in u..u+1, relativeLog u v^4
    let μ := volumeShellMeasure (Space n) u (u+1)
    |(∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) -
      (1-2*t*J1+2*t^2*J2-(4/3)*t^3*J3+(2/3)*t^4*J4)| ≤ 32*t^5 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let L := relativeLog u
  let E (v : ℝ) := Real.exp (-(2*(t*L v)))
  let μ := volumeShellMeasure (Space n) u (u+1)
  have hS :
      (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) =
        ∫ v in u..u+1,E v := by
    have hU : 0<u+1 := by linarith
    have hR : (radius n (u+1))^2 = (u+1)^(2/((n:ℝ)+1)) := by
      change ((u+1)^(((n:ℝ)+1)⁻¹))^2 = _
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      push_cast
      ring
    have heq : E = fun v => Real.exp (-(2/((n:ℝ)+1))*relativeLog u v) := by
      funext v
      unfold E L t
      congr 1
      ring
    rw [heq,relativeLog_exp_integral_eq_rpow hu (by positivity),hR]
    unfold μ
    rw [shell_pair_second_moment (n:=n) hu]
    field_simp [show (u+1)^(2/((n:ℝ)+1)) ≠ 0 from (Real.rpow_pos_of_pos hU _).ne']
  have hLm : Measurable L := by unfold L relativeLog; fun_prop
  have hJ5 : (∫ v in u..u+1,L v^5)≤120 := by
    have h := (relativeLog_moment_bounds hu 5).2
    norm_num [Nat.factorial] at h
    exact h
  rw [hS]
  exact exp_neg_quartic_integral_global u t (by positivity) L hLm
    (fun _ hv => relativeLog_nonneg hu hv) (relativeLog_pow_integrable hu) hJ5

#print axioms shell_normalized_actual_second_fourth_taylor_all
end VarianceRadialError
