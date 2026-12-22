/- SPDX-License-Identifier: MIT -/
import ShellActualRemainderLipschitz
import ShellRadiusLinearBridge
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar

/-- The actual Lipschitz remainder bound holds between eventual exact
minimizing shells and the unique limiting volume parameter. -/
theorem shell_minimizer_actual_lipschitz_remainder (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ K > 0, ∀ᶠ n in atTop,
      |actualShellVarianceRemainder n (u n)-
        actualShellVarianceRemainder n (volumeParameter r)| ≤
      K/((n:ℝ)+1)^3*|u n-volumeParameter r| := by
  let uStar := volumeParameter r
  have huStar : 0 < uStar := volumeParameter_pos hr
  have ht : Tendsto u atTop (𝓝 uStar) := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hI : ∀ᶠ n in atTop, u n ∈ Icc (uStar/2) (2*uStar) :=
    (ht.eventually (Ioo_mem_nhds (by linarith : uStar/2<uStar)
      (by linarith : uStar<2*uStar))).mono (fun _ h => ⟨h.1.le,h.2.le⟩)
  obtain ⟨K,hK,N,hLip⟩ := actualShellVarianceRemainder_lipschitz_compact
    (ε := uStar/2) (U := 2*uStar) (by positivity) (by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N,hI] with n hn hi
  have hs : uStar ∈ Icc (uStar/2) (2*uStar) := ⟨by linarith,by linarith⟩
  exact hLip n hn (u n) hi uStar hs

/-- Actual exact optimizing shell logarithmic parameter has error O(d^-1). -/
theorem shell_minimizer_log_parameter_linear_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ n in atTop, |parameter (u n)-r| ≤ C/((n:ℝ)+1) := by
  obtain ⟨K,hK,hLip⟩ := shell_minimizer_actual_lipschitz_remainder u hr hroot hmin
  exact shell_minimizer_log_parameter_linear_rate_of_lipschitz u hr hroot hK hmin hLip

/-- Actual exact optimizing shell inner-volume parameter has error O(d^-1). -/
theorem shell_minimizer_volume_parameter_linear_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ n in atTop, |u n-volumeParameter r| ≤ C/((n:ℝ)+1) := by
  obtain ⟨K,hK,hLip⟩ := shell_minimizer_actual_lipschitz_remainder u hr hroot hmin
  exact shell_minimizer_volume_parameter_linear_rate_of_lipschitz u hr hroot hK hmin hLip

/-- Actual radii of exact minimizing shells have second-order quantitative
accuracy: a_d/R_d=1−2r/d+O(d^-2). -/
theorem shell_minimizer_radius_ratio_linear_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ n in atTop,
      |radius n (u n)/radius n (u n+1)-(1-2*r/((n:ℝ)+1))| ≤ C/((n:ℝ)+1)^2 :=
  shell_minimizer_radius_ratio_linear_bridge u hr hroot hmin
    (shell_minimizer_log_parameter_linear_rate u hr hroot hmin)

#print axioms shell_minimizer_actual_lipschitz_remainder
#print axioms shell_minimizer_log_parameter_linear_rate
#print axioms shell_minimizer_volume_parameter_linear_rate
#print axioms shell_minimizer_radius_ratio_linear_rate
end VarianceRadialError
