/- SPDX-License-Identifier: MIT -/
import ShellVarianceOptimizerRate
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace VarianceRadialError
open ShellHighDimScalar

/-- Quantitative leading correction for the true radius ratio of exact
minimizing shells. Squared deviation of d(1-a/R) from 2r is O(1/d). -/
theorem shell_minimizer_radius_gap_squared_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      (((n:ℝ)+1)*(1-radius n (u n)/radius n (u n+1))-2*r)^2 ≤ C/((n:ℝ)+1) := by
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
  obtain ⟨A,hA,hRate⟩ := shell_minimizer_log_parameter_squared_rate u hr hroot hmin
  refine ⟨128*r^4+8*A,by positivity,?_⟩
  filter_upwards [hI,hT.eventually (lt_mem_nhds huStar),hRate] with n hIn hnPos hnRate
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let z := parameter (u n)
  let L := relativeLog (u n) (u n)
  let f := d*(1-radius n (u n)/radius n (u n+1))
  let x := t*L
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t,d]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hz0 : 0 ≤ z := by dsimp [z]; exact (parameter_pos hnPos).le
  have hzB : z ≤ 2*r := hIn.2
  have hLz : L = 2*z := by dsimp [L,z,relativeLog,parameter]; ring
  have hL0 : 0 ≤ L := by rw [hLz]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hR : 0 < radius n (u n+1) := Real.rpow_pos_of_pos (by linarith) _
  have he : radius n (u n)/radius n (u n+1) = Real.exp (-x) := by
    rw [radius_eq_relativeExp hnPos.le hnPos]
    have hh : -relativeLog (u n) (u n) / ((n:ℝ)+1) = -x := by
      dsimp [x,t,d,L]
      ring
    rw [hh]
    field_simp [hR.ne']
  have hf : f = d*(1-Real.exp (-x)) := by dsimp [f]; rw [he]
  have hExpLo : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hExpHi : Real.exp (-x) ≤ 1-x+x^2/2 := sub_nonneg.mp (exp_neg_taylor_sq hx).1
  have hExpL := mul_le_mul_of_nonneg_left hExpLo hd.le
  have hExpU := mul_le_mul_of_nonneg_left hExpHi hd.le
  have hdT : d*t = 1 := by dsimp [t]; field_simp
  have hdX : d*x = L := by dsimp [x]; rw [← mul_assoc,hdT,one_mul]
  have hdX2 : d*x^2 = t*L^2 := by
    have h : d*x^2 = (d*t)*t*L^2 := by dsimp [x]; ring
    rw [h,hdT,one_mul]
  have hBound : 0 ≤ L-f ∧ L-f ≤ t*L^2/2 := by
    rw [hf]
    constructor <;> linarith only [hExpL,hExpU,hdX,hdX2]
  have hL2 : L^2 ≤ 16*r^2 := by rw [hLz]; nlinarith [pow_le_pow_left₀ hz0 hzB 2]
  have hGap : |f-2*z| ≤ 8*r^2*t := by
    rw [← hLz, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hBound.1))]
    have h := mul_le_mul_of_nonneg_left hL2 ht.le
    linarith only [h,hBound.2]
  have hGap2 := pow_le_pow_left₀ (abs_nonneg (f-2*z)) hGap 2
  rw [sq_abs] at hGap2
  have hFinal : (f-2*r)^2 ≤ (128*r^4+8*A)*t := by
    change (z-r)^2 ≤ A/d at hnRate
    have hRate' : (z-r)^2 ≤ A*t := by
      dsimp [t]
      simpa only [div_eq_mul_inv,one_mul] using hnRate
    have hCross := sq_nonneg ((f-2*z)-2*(z-r))
    have htBound := mul_le_mul_of_nonneg_left ht2 (show 0≤128*r^4 by positivity)
    nlinarith only [hGap2,hRate',hCross,htBound]
  change (f-2*r)^2 ≤ (128*r^4+8*A)/d
  convert hFinal using 1
  ring

/-- Squared error of the true inner/outer radius ratio from 1−2r/d is O(d⁻³),
equivalently the radius-ratio error is O(d⁻³/²). -/
theorem shell_minimizer_radius_ratio_squared_rate (u : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hroot : zcoth r = 3/2)
    (hmin : ∀ᶠ n in atTop, 0 ≤ u n ∧
      ∀ v ≥ 0, actualShellVariance n (u n) ≤ actualShellVariance n v) :
    ∃ C > 0, ∀ᶠ (n : ℕ) in atTop,
      (radius n (u n)/radius n (u n+1)-(1-2*r/((n:ℝ)+1)))^2 ≤ C/((n:ℝ)+1)^3 := by
  obtain ⟨C,hC,hRate⟩ := shell_minimizer_radius_gap_squared_rate u hr hroot hmin
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate] with n hnRate
  let d : ℝ := (n:ℝ)+1
  let a := radius n (u n)/radius n (u n+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have he : d*(1-a)-2*r = -(d*(a-(1-2*r/d))) := by
    field_simp [hd.ne']
    ring
  change (d*(1-a)-2*r)^2 ≤ C/d at hnRate
  rw [he,neg_sq,mul_pow] at hnRate
  change (a-(1-2*r/d))^2 ≤ C/d^3
  have hh : d^2*(a-(1-2*r/d))^2 ≤ d^2*(C/d^3) := by
    convert hnRate using 1
    field_simp [hd.ne']
  exact le_of_mul_le_mul_left hh (sq_pos_of_pos hd)

#print axioms shell_minimizer_radius_gap_squared_rate
#print axioms shell_minimizer_radius_ratio_squared_rate
end VarianceRadialError
