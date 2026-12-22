/- SPDX-License-Identifier: MIT -/
import ShellHighDimQuadraticGrowth
import ShellVarianceOptimizerRadius
import Mathlib.Analysis.Calculus.MeanValue
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace ShellHighDimScalar

theorem volumeParameter_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt volumeParameter (-(2*Real.exp (2*z))/(Real.exp (2*z)-1)^2) z := by
  have hden : Real.exp (2*z)-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
  have h := ((((hasDerivAt_id' z).const_mul 2).exp).sub_const 1).inv hden
  change HasDerivAt volumeParameter _ z at h
  convert h using 1
  simp
  ring

/-- The inverse hyperbolic parameter map is Lipschitz on the compact
positive interval used for the quadratic growth estimate. -/
theorem volumeParameter_local_lipschitz {r : ℝ} (hr : 0 < r) :
    ∃ B > 0, ∀ z ∈ Icc (r/2) (2*r),
      |volumeParameter z-volumeParameter r| ≤ B*|z-r| := by
  let I := Icc (r/2) (2*r)
  let D (z : ℝ) := -(2*Real.exp (2*z))/(Real.exp (2*z)-1)^2
  have hrI : r ∈ I := ⟨by linarith,by linarith⟩
  have hpos (z : ℝ) (hz : z ∈ I) : 0 < z := by
    have h : r/2 ≤ z := hz.1
    linarith
  have hc : ContinuousOn (fun z => |D z|) I := by
    intro z hz
    have hden : Real.exp (2*z)-1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hpos z hz]))).ne'
    have hh : ContinuousAt D z := by
      unfold D
      fun_prop (disch := exact pow_ne_zero _ hden)
    exact hh.abs.continuousWithinAt
  obtain ⟨q,hq,hMax⟩ := (isCompact_Icc : IsCompact I).exists_isMaxOn ⟨r,hrI⟩ hc
  let B := |D q|+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro z hz
  have hDiff (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ volumeParameter x :=
    (volumeParameter_hasDerivAt (hpos x hx)).differentiableAt
  have hBound (x : ℝ) (hx : x ∈ I) : ‖deriv volumeParameter x‖ ≤ B := by
    rw [(volumeParameter_hasDerivAt (hpos x hx)).deriv, Real.norm_eq_abs]
    change |D x| ≤ |D q|+1
    exact (hMax hx).trans (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hDiff hBound (convex_Icc _ _) hrI hz
  simpa only [Real.norm_eq_abs] using h

#print axioms volumeParameter_hasDerivAt
#print axioms volumeParameter_local_lipschitz
end ShellHighDimScalar

namespace VarianceRadialError
open ShellHighDimScalar

/-- Squared logarithmic parameter error of exact minimizing shells is O(1/d),
with an existential positive constant independent of d. -/
theorem shell_minimizer_log_parameter_squared_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ n in atTop, (parameter (u n)-r)^2 ≤ C/((n:ℝ)+1) := by
  let uStar := volumeParameter r
  obtain ⟨huStar,hOpt⟩ := actualHighDimCoefficient_root_optimum hr hroot
  have hT : Tendsto u atTop (𝓝 uStar) := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hZcont : ContinuousAt parameter uStar := by
    unfold parameter
    fun_prop (disch := positivity)
  have hZ : Tendsto (fun n => parameter (u n)) atTop (𝓝 r) := by
    have h := hZcont.tendsto.comp hT
    change Tendsto (fun n => parameter (u n)) atTop (𝓝 (parameter uStar)) at h
    rwa [parameter_volumeParameter hr] at h
  have hI : ∀ᶠ n in atTop, parameter (u n) ∈ Icc (r/2) (2*r) :=
    (hZ.eventually (Ioo_mem_nhds (by linarith : r/2<r) (by linarith : r<2*r))).mono
      (fun _ h => ⟨h.1.le,h.2.le⟩)
  obtain ⟨k,hk,hGrowth⟩ := coefficient_local_quadratic_growth hr hroot
  refine ⟨10000/k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1440:ℕ),hmin,hT.eventually (lt_mem_nhds huStar),hI] with n hn hm hpu hi
  have hgap := (shell_competitive_coefficient_gap (by omega : 1440 ≤ n+1)
    hm.1 huStar.le (fun v hv => (hOpt v hv).1) (hm.2 0 (by norm_num))
    (err := 0) (by simpa using hm.2 uStar huStar.le)).2
  have he1 := actualHighDimCoefficient_eq_volume hpu
  have he2 := actualHighDimCoefficient_eq_volume huStar
  rw [he1,he2,volumeCoefficient_eq_coefficient hpu,volumeCoefficient_eq_coefficient huStar,
    parameter_volumeParameter hr,zero_add] at hgap
  have hg := (hGrowth (parameter (u n)) hi).trans hgap
  have hb : (parameter (u n)-r)^2 ≤ (10000*(1/((n:ℝ)+1)))/k :=
    (le_div_iff₀ hk).mpr (by linarith only [hg])
  convert hb using 1
  ring

/-- Squared actual inner-volume parameter error is O(1/d), i.e. the
parameter itself is O(d⁻¹/²) from its unique asymptotic optimum. -/
theorem shell_minimizer_volume_parameter_squared_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ n in atTop, (u n-volumeParameter r)^2 ≤ C/((n:ℝ)+1) := by
  let uStar := volumeParameter r
  have huStar : 0 < uStar := volumeParameter_pos hr
  have hT : Tendsto u atTop (𝓝 uStar) := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hZcont : ContinuousAt parameter uStar := by
    unfold parameter
    fun_prop (disch := positivity)
  have hZ : Tendsto (fun n => parameter (u n)) atTop (𝓝 r) := by
    have h := hZcont.tendsto.comp hT
    change Tendsto (fun n => parameter (u n)) atTop (𝓝 (parameter uStar)) at h
    rwa [parameter_volumeParameter hr] at h
  have hI : ∀ᶠ n in atTop, parameter (u n) ∈ Icc (r/2) (2*r) :=
    (hZ.eventually (Ioo_mem_nhds (by linarith : r/2<r) (by linarith : r<2*r))).mono
      (fun _ h => ⟨h.1.le,h.2.le⟩)
  obtain ⟨B,hB,hLip⟩ := volumeParameter_local_lipschitz hr
  obtain ⟨A,hA,hRate⟩ := shell_minimizer_log_parameter_squared_rate u hr hroot hmin
  refine ⟨B^2*A,by positivity,?_⟩
  filter_upwards [hI,hT.eventually (lt_mem_nhds huStar),hRate] with n hnI hnPos hnRate
  have h := hLip (parameter (u n)) hnI
  rw [volumeParameter_parameter hnPos] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow,sq_abs,sq_abs] at h2
  calc
    _ ≤ B^2*(parameter (u n)-r)^2 := h2
    _ ≤ B^2*(A/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hnRate (sq_nonneg B)
    _ = _ := by ring

#print axioms shell_minimizer_log_parameter_squared_rate
#print axioms shell_minimizer_volume_parameter_squared_rate
end VarianceRadialError
