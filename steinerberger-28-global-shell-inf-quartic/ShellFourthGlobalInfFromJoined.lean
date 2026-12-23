/- SPDX-License-Identifier: MIT -/
import ShellFourthActualAbsoluteJoined
import ShellVarianceBorelOptimal
import ShellThirdRootCoefficient
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Filter Set MeasureTheory Metric
open scoped ENNReal Topology
open ShellHighDimScalar VarianceCut DistanceVariancePolar VarianceSphereHeight VarianceDGeFive DistanceVarianceSet
namespace VarianceRadialError

def fourthLowerThirdClosed (r : ℝ) : ℝ :=
  let H := Real.log (2*Real.sinh r)
  H^2-2*H*r^2+5*H/8-15*r^2/4+455/64

def fourthOptimizedCoefficient (r : ℝ) : ℝ :=
  let H := Real.log (2*Real.sinh r)
  (-(shiftSlope r)^2 / (2*shiftCurvature r) - (2/3)*H^3 + (2*r^2-5/8)*H^2 +
    (15*r^2/2-455/32)*H + 11*r^4/24 + 289*r^2/32 - 16363/1024)

/-- The attained normalized global shell infimum has a fourth-order
coefficient, with both lower-order coefficients explicitly evaluated. -/
theorem shell_variance_inf_absolute_fourth_limit {r : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2) :
    Tendsto (fun n : ℕ =>
      let t : ℝ := 1/((n:ℝ)+1)
      ((n:ℝ)+1)^4*(shellVarianceInf n-
        (t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+t^3*fourthLowerThirdClosed r)))
      atTop (𝓝 (fourthOptimizedCoefficient r)) := by
  classical
  have hex : ∀ n : ℕ, ∃ u : ℝ, 5≤n+1 →
      0≤u ∧ actualShellVariance n u=shellVarianceInf n ∧
      ∀ v≥0, actualShellVariance n u≤actualShellVariance n v := by
    intro n
    by_cases hn : 5≤n+1
    · obtain ⟨u,hu,hI,hmin,_,_⟩ := normalized_borel_optimum_eq_shellInf (n:=n) hn
      refine ⟨u,fun _ => ⟨hu.le,hI,?_⟩⟩
      intro v hv
      have hh := hmin (volumeShell (Space n) v (v+1)) (volumeShell_measurable _ _ _)
        (shell_volume_eq_unitBallVolume n hv)
      rw [normalized_shell_pairEvariance_eq n hv,← hI] at hh
      have hvv : 0≤actualShellVariance n v := by
        let μ := volumeShellMeasure (Space n) v (v+1)
        have hμ := volumeShellMeasure_one_centered (Space n) hv
        let _ := hμ.probability
        change 0≤pairVariance μ
        exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)
      exact (ENNReal.ofReal_le_ofReal_iff hvv).mp hh
    · exact ⟨0,fun h => (hn h).elim⟩
  choose u hu using hex
  have he : ∀ᶠ n : ℕ in atTop, 5≤n+1 :=
    (eventually_ge_atTop (4:ℕ)).mono (fun _ h => by omega)
  have hmin : ∀ᶠ n : ℕ in atTop, 0≤u n ∧ ∀ v≥0, actualShellVariance n (u n)≤actualShellVariance n v :=
    he.mono fun n hn => ⟨(hu n hn).1,(hu n hn).2.2⟩
  have h := shell_minimizer_absolute_fourth_limit u hr hroot hmin
  dsimp only at h
  rw [(actualHighDimCoefficient_root_value hr hroot).2.2,unscaledThirdCoeff_at_root hr hroot] at h
  unfold fourthOptimizedCoefficient
  apply h.congr'
  filter_upwards [he] with n hn
  simp only [(hu n hn).2.1,fourthLowerThirdClosed]

#print axioms shell_variance_inf_absolute_fourth_limit
end VarianceRadialError
