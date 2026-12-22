/- SPDX-License-Identifier: MIT -/
import ShellVarianceOptimizerRate
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar

/-- Unscaled actual shell variance minus the first two high-dimensional
terms; its Lipschitz estimate is the hypothesis consumed by this bridge. -/
def actualShellVarianceRemainder (n : ℕ) (u : ℝ) : ℝ :=
    actualShellVariance n u -
      (1/(2*((n:ℝ)+1)) + actualHighDimCoefficient u/((n:ℝ)+1)^2)

private theorem linear_from_quadratic {k t b x : ℝ}
    (hk : 0 < k) (hx : 0 ≤ x) (hbt : 0 ≤ b*t) (h : k*x^2 ≤ b*t*x) :
    x ≤ b*t/k := by
  by_cases hz : x=0
  · subst x
    exact div_nonneg hbt hk.le
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    apply (le_div_iff₀ hk).mpr
    apply le_of_mul_le_mul_right _ hx0
    nlinarith

/-- Improved parameter rate from the actual remainder comparison.  The
new Lipschitz premise must be obtained from the actual radial/angular
integrals; the earlier value-only error estimate does not imply it. -/
theorem shell_minimizer_log_parameter_linear_rate_of_lipschitz (u : ℕ → ℝ) {r K : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2) (hK : 0 < K)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v)
    (hLip : ∀ᶠ n in atTop,
      |actualShellVarianceRemainder n (u n)-
        actualShellVarianceRemainder n (volumeParameter r)| ≤
        K/((n:ℝ)+1)^3*|u n-volumeParameter r|) :
    ∃ C > 0, ∀ᶠ n in atTop, |parameter (u n)-r| ≤ C/((n:ℝ)+1) := by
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
  obtain ⟨k,hk,hGrowth⟩ := coefficient_local_quadratic_growth hr hroot
  obtain ⟨B,hB,hParam⟩ := volumeParameter_local_lipschitz hr
  refine ⟨K*B/k,by positivity,?_⟩
  filter_upwards [hmin,hT.eventually (lt_mem_nhds huStar),hI,hLip] with n hm hpu hi hL
  let d : ℝ := (n:ℝ)+1
  let z := parameter (u n)
  have hd : 0 < d := by dsimp [d]; positivity
  have hComp : actualShellVariance n (u n) ≤ actualShellVariance n uStar := hm.2 uStar huStar.le
  have hParam' := hParam z hi
  rw [volumeParameter_parameter hpu] at hParam'
  have hCoeff : actualHighDimCoefficient (u n) = coefficient z := by
    rw [actualHighDimCoefficient_eq_volume hpu,volumeCoefficient_eq_coefficient hpu]
  have hCoeffStar : actualHighDimCoefficient uStar = coefficient r := by
    rw [actualHighDimCoefficient_eq_volume huStar,volumeCoefficient_eq_coefficient huStar,
      parameter_volumeParameter hr]
  have hgap : (coefficient z-coefficient r)/d^2 ≤
      actualShellVarianceRemainder n uStar-actualShellVarianceRemainder n (u n) := by
    unfold actualShellVarianceRemainder
    rw [hCoeff,hCoeffStar]
    change actualShellVariance n (u n) ≤ actualShellVariance n uStar at hComp
    dsimp [d]
    rw [sub_div]
    linarith only [hComp]
  have hL' : actualShellVarianceRemainder n uStar-actualShellVarianceRemainder n (u n) ≤
      K/d^3*|u n-uStar| := by
    rw [abs_sub_comm] at hL
    exact (le_abs_self _).trans hL
  have hg := (div_le_div_of_nonneg_right (hGrowth z hi) (sq_nonneg d)).trans (hgap.trans hL')
  have hF : k*(z-r)^2 ≤ K/d*|u n-uStar| := by
    have h' := mul_le_mul_of_nonneg_right hg (sq_nonneg d)
    have e1 : (k*(z-r)^2/d^2)*d^2 = k*(z-r)^2 := by field_simp [hd.ne']
    have e2 : (K/d^3*|u n-uStar|)*d^2 = K/d*|u n-uStar| := by field_simp [hd.ne']
    rwa [e1,e2] at h'
  have hSq : k*|z-r|^2 ≤ (K*B)*(1/d)*|z-r| := by
    rw [sq_abs]
    calc
      _ ≤ K/d*|u n-uStar| := hF
      _ ≤ K/d*(B*|z-r|) := mul_le_mul_of_nonneg_left hParam' (by positivity)
      _ = _ := by ring
  have hRate := linear_from_quadratic hk (abs_nonneg (z-r)) (by positivity) hSq
  change |z-r| ≤ (K*B/k)/d
  convert hRate using 1
  ring

theorem shell_minimizer_volume_parameter_linear_rate_of_lipschitz (u : ℕ → ℝ) {r K : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2) (hK : 0 < K)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v)
    (hLip : ∀ᶠ n in atTop,
      |actualShellVarianceRemainder n (u n)-
        actualShellVarianceRemainder n (volumeParameter r)| ≤
        K/((n:ℝ)+1)^3*|u n-volumeParameter r|) :
    ∃ C > 0, ∀ᶠ n in atTop, |u n-volumeParameter r| ≤ C/((n:ℝ)+1) := by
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
  obtain ⟨B,hB,hParam⟩ := volumeParameter_local_lipschitz hr
  obtain ⟨C,hC,hRate⟩ := shell_minimizer_log_parameter_linear_rate_of_lipschitz u hr hroot hK hmin hLip
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [hI,hT.eventually (lt_mem_nhds huStar),hRate] with n hi hnPos hnRate
  have h := hParam (parameter (u n)) hi
  rw [volumeParameter_parameter hnPos] at h
  calc
    _ ≤ B*|parameter (u n)-r| := h
    _ ≤ B*(C/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left hnRate hB.le
    _ = _ := by ring

#print axioms shell_minimizer_log_parameter_linear_rate_of_lipschitz
#print axioms shell_minimizer_volume_parameter_linear_rate_of_lipschitz
end VarianceRadialError
