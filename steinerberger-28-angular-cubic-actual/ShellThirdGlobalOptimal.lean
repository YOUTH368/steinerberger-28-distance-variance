/- SPDX-License-Identifier: MIT -/
import ShellActualThirdVarianceTaylor
import ShellThirdBorelBridge
import ShellThirdRootCoefficient
set_option warningAsError true
noncomputable section
open Filter Set MeasureTheory Metric
open scoped ENNReal Topology
open ShellHighDimScalar VarianceCut DistanceVariancePolar VarianceSphereHeight VarianceDGeFive DistanceVarianceSet
namespace VarianceRadialError

/-- The explicit third coefficient of the optimum. -/
def thirdCoefficientClosed (r : ℝ) : ℝ :=
  let H := Real.log (2*Real.sinh r)
  H^2-2*H*r^2+5*H/8-15*r^2/4+455/64

theorem rootThirdCoefficient_closed {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    rootThirdCoefficient r=thirdCoefficientClosed r := unscaledThirdCoeff_at_root hr hroot

private theorem actual_third_expansion_near_root {r : ℝ} (hr : 0<r) :
    ∃ K>0, ∀ᶠ n : ℕ in atTop, ∀ v∈Icc (volumeParameter r/2) (2*volumeParameter r),
      |actualShellVariance n v-(1/(2*((n:ℝ)+1))+actualHighDimCoefficient v/((n:ℝ)+1)^2+
        actualHighDimThirdCoefficient v/((n:ℝ)+1)^3)|≤K/((n:ℝ)+1)^4 := by
  have hu : 0<volumeParameter r := volumeParameter_pos hr
  obtain ⟨K,hK,N,hT⟩ := shell_unnormalized_actual_variance_third_taylor_compact
    (ε:=volumeParameter r/2) (U:=2*volumeParameter r) (by positivity) (by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro v hv
  have h := hT n hn v hv
  dsimp only at h
  simp only [pow_one] at h
  change |actualShellVariance n v-((1/((n:ℝ)+1))/2+
    (1/((n:ℝ)+1))^2*actualHighDimCoefficient v+
    (1/((n:ℝ)+1))^3*actualHighDimThirdCoefficient v)|≤K*(1/((n:ℝ)+1))^4 at h
  let d : ℝ := (n:ℝ)+1
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hE : 1/(2*d)+actualHighDimCoefficient v/d^2+actualHighDimThirdCoefficient v/d^3=
      (1/d)/2+(1/d)^2*actualHighDimCoefficient v+(1/d)^3*actualHighDimThirdCoefficient v := by
    field_simp [hd]
  have hR : K/d^4=K*(1/d)^4 := by field_simp [hd]
  change |actualShellVariance n v-(1/(2*d)+actualHighDimCoefficient v/d^2+actualHighDimThirdCoefficient v/d^3)|≤K/d^4
  rw [hE,hR]
  exact h

/-- Actual minimized shell variance, with fourth-order remainder. -/
theorem shell_variance_inf_third_taylor {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      let t : ℝ := 1/((n:ℝ)+1)
      |shellVarianceInf n -(t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+
        t^3*thirdCoefficientClosed r)|≤C*t^4 := by
  obtain ⟨K,hK,hExp⟩ := actual_third_expansion_near_root hr
  simpa only [rootThirdCoefficient_closed hr hroot] using shell_inf_third_value_of_expansion hr hroot hK hExp

/-- The actual globally minimizing extended variance for all measurable
sets of any prescribed positive finite volume has an explicit third-order
asymptotic with a fourth-order remainder scaled by squared volume radius.
The optimizing set is an actual positive-hole shell. The optimum property
includes infinite-second-moment competitors. -/
theorem arbitrary_volume_borel_optimal_third_taylor {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    ∃ C>0, ∃ N : ℕ, ∀ n≥N, ∀ (v : ℝ≥0∞), v≠0 → v≠∞ → ∃ u>0,
      let ρ := volumeScaleRadius n v
      let d := Module.finrank ℝ (Space n)
      let S := volumeShell (Space n) (ρ^d*u) (ρ^d*(u+1))
      let V := pairEvariance (uniformOn v S)
      let t : ℝ := 1/((n:ℝ)+1)
      0<ρ ∧ 0<ρ^d*u ∧ ρ^d*u<ρ^d*(u+1) ∧
      MeasurableSet S ∧ (volume : Measure (Space n)) S=v ∧ V≠∞ ∧
      (∀ T : Set (Space n), MeasurableSet T → (volume : Measure (Space n)) T=v →
        V≤pairEvariance (uniformOn v T)) ∧
      |V.toReal-ρ^2*(t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+t^3*thirdCoefficientClosed r)|≤C*ρ^2*t^4 := by
  obtain ⟨K,hK,hExp⟩ := actual_third_expansion_near_root hr
  simpa only [rootThirdCoefficient_closed hr hroot] using arbitrary_volume_borel_optimal_third_of_expansion hr hroot hK hExp

#print axioms rootThirdCoefficient_closed
#print axioms shell_variance_inf_third_taylor
#print axioms arbitrary_volume_borel_optimal_third_taylor
end VarianceRadialError
