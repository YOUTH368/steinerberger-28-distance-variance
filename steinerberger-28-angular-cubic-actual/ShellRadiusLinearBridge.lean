/- SPDX-License-Identifier: MIT -/
import ShellLinearRateBridge
import ShellVarianceRadiusRate
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar

/-- Transfer a linear logarithmic-parameter rate to the actual ratio of
the inner and outer radii, retaining the first-order asymptotic term. -/
theorem shell_minimizer_radius_ratio_linear_bridge (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v)
    (hRate : ∃ A > 0, ∀ᶠ n in atTop, |parameter (u n)-r| ≤ A/((n:ℝ)+1)) :
    ∃ C > 0, ∀ᶠ n in atTop,
      |radius n (u n)/radius n (u n+1)-(1-2*r/((n:ℝ)+1))| ≤ C/((n:ℝ)+1)^2 := by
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
  obtain ⟨A,hA,hRA⟩ := hRate
  refine ⟨8*r^2+2*A,by positivity,?_⟩
  filter_upwards [hI,hT.eventually (lt_mem_nhds huStar),hRA] with n hi hnPos hnRate
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let z := parameter (u n)
  let x := 2*z*t
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hz : 0 ≤ z := (parameter_pos hnPos).le
  have hzB : z ≤ 2*r := hi.2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hR : 0 < radius n (u n+1) := Real.rpow_pos_of_pos (by linarith) _
  have he : radius n (u n)/radius n (u n+1)=Real.exp (-x) := by
    rw [radius_eq_relativeExp hnPos.le hnPos]
    have hh : -relativeLog (u n) (u n)/((n:ℝ)+1)=-x := by
      dsimp [x,t,d,z,relativeLog,parameter]
      ring
    rw [hh]
    field_simp [hR.ne']
  have hLo : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hHi : Real.exp (-x) ≤ 1-x+x^2/2 := sub_nonneg.mp (exp_neg_taylor_sq hx).1
  have hExp : |Real.exp (-x)-(1-x)| ≤ x^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
    linarith
  have hB : x^2/2 ≤ 8*r^2*t^2 := by
    have hZ2 := mul_self_le_mul_self hz hzB
    dsimp [x]
    nlinarith only [mul_le_mul_of_nonneg_right hZ2 (sq_nonneg t)]
  have hdif : |(1-x)-(1-2*r*t)| ≤ 2*A*t^2 := by
    have heq : (1-x)-(1-2*r*t)=-(2*t*(z-r)) := by dsimp [x]; ring
    rw [heq,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤2*t)]
    change |z-r| ≤ A/d at hnRate
    calc
      _ ≤ 2*t*(A/d) := mul_le_mul_of_nonneg_left hnRate (by positivity)
      _ = _ := by dsimp [t]; ring
  rw [he]
  change |Real.exp (-x)-(1-2*r/d)| ≤ (8*r^2+2*A)/d^2
  have hRewrite : 1-2*r/d = 1-2*r*t := by dsimp [t]; ring
  rw [hRewrite,show Real.exp (-x)-(1-2*r*t) =
      (Real.exp (-x)-(1-x))+((1-x)-(1-2*r*t)) by ring]
  calc
    _ ≤ |Real.exp (-x)-(1-x)|+|(1-x)-(1-2*r*t)| := abs_add_le _ _
    _ ≤ 8*r^2*t^2+2*A*t^2 := add_le_add (hExp.trans hB) hdif
    _ = _ := by dsimp [t]; ring

#print axioms shell_minimizer_radius_ratio_linear_bridge
end VarianceRadialError
