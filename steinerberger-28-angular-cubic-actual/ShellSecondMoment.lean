/- SPDX-License-Identifier: MIT -/
import ShellVarianceCubic

set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

/-- The exact squared-distance moment, including a zero inner radius. -/
theorem shell_pair_second_moment {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    let d : ℝ := (n:ℝ)+1
    let μ := volumeShellMeasure (Space n) u (u+1)
    (∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ) =
      2 * (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d)) := by
  dsimp only
  let E := Space n
  let μ := volumeShellMeasure E u (u+1)
  let d : ℝ := (n:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  have hc := volumeShellMeasure_one_centered E hu
  let := hc.probability
  change (∫ p : E × E, ‖p.1-p.2‖^2 ∂μ.prod μ) =
    2 * (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d))
  rw [centered_pair_square μ hc.firstMoment hc.h₂ hc.centered]
  have hrad : (∫ z : E, ‖z‖^2 ∂μ) = ∫ v in u..u+1, v^(2/d) := by
    have hw : u ≤ u+1 := by linarith
    change (∫ z : E, ‖z‖^2 ∂volumeShellMeasure E u (u+1)) = _
    rw [integral_shell_volumeCoordinate_continuous E hu hw _ (by fun_prop)]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv₀ : 0 ≤ v := hu.trans ((show v ∈ Icc u (u+1) by simpa only [Set.uIcc_of_le hw] using hv).1)
    have hω (ω : sphere (0:E) 1) :
        ‖v^((Module.finrank ℝ E : ℝ)⁻¹) • ω.1‖^2 = v^(2/d) := by
      have hdim : Module.finrank ℝ E = n+1 := finrank_space n
      rw [norm_smul, mem_sphere_zero_iff_norm.mp ω.2, mul_one, hdim]
      have hn : 0 ≤ v^((↑(n+1):ℝ)⁻¹) := Real.rpow_nonneg hv₀ _
      rw [Real.norm_of_nonneg hn, ← Real.rpow_mul_natCast hv₀]
      congr 1
      push_cast
      dsimp [d]
      ring
    let := sphereLaw_probability E
    simp_rw [hω, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hrad, integral_rpow (Or.inl ((by norm_num : (-1:ℝ) < 0).trans (by positivity : 0 < 2/d)))]
  rw [add_comm (2/d) (1:ℝ)]

/-- Approximation using an evaluated second moment and a double integral for the mean. -/
theorem shell_variance_cubic_error_explicit_second {n : ℕ} (hn : 2 ≤ n)
    {u : ℝ} (hu : 0 < u) :
    let d : ℝ := (n:ℝ)+1
    let R := radius n (u+1)
    let μ := volumeShellMeasure (Space n) u (u+1)
    let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
    let A := 2 * (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d)) - P^2
    0 ≤ pairDistanceVariance μ - A ∧
      pairDistanceVariance μ - A ≤ 210 * R^2 / (d*(d+2)*(d+4)*(d+6)) := by
  have h := shell_variance_cubic_error hn hu
  dsimp only at h ⊢
  rw [shell_pair_second_moment (n := n) hu.le] at h
  exact h

#print axioms shell_pair_second_moment
#print axioms shell_variance_cubic_error_explicit_second
end VarianceRadialError
