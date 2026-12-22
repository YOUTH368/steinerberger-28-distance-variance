/- SPDX-License-Identifier: MIT -/
import ShellActualOptimizerShift

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Filter Set
open scoped Topology
open ShellHighDimScalar ShellShiftPerturbation
namespace VarianceRadialError

private theorem shellTime_div_limit (u : ℕ→ℝ) {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2)
    (hmin : ∀ᶠ n in atTop,0≤u n ∧ ∀ v≥0,actualShellVariance n (u n)≤actualShellVariance n v) :
    Tendsto (fun n=>(parameter (u n)-r)/shellTaylorTime n) atTop (𝓝 (shiftLimit r)) := by
  simpa [shellTaylorTime,div_eq_mul_inv,mul_comm] using shell_minimizer_log_shift_limit u hr hroot hmin

/-- Second-order expansion of the actual optimal inner-to-outer radius
ratio. The positive limiting parameter is characterized by z coth z=3/2. -/
theorem shell_minimizer_radius_ratio_second_limit (u : ℕ→ℝ) {r : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2)
    (hmin : ∀ᶠ n in atTop,0≤u n ∧
      ∀ v≥0,actualShellVariance n (u n)≤actualShellVariance n v) :
    Tendsto (fun n : ℕ => (((n:ℝ)+1)^2)*
      (radius n (u n)/radius n (u n+1)-(1-2*r/((n:ℝ)+1)))) atTop
      (𝓝 (2*r^2-2*shiftLimit r)) := by
  let uStar := volumeParameter r
  let z : ℕ → ℝ := fun n => parameter (u n)
  let t := shellTaylorTime
  let x : ℕ → ℝ := fun n => 2*z n*t n
  let E : ℕ → ℝ := fun n =>
    (Real.exp (-x n)-(1-x n+(x n)^2/2))/(t n)^2
  have huStar := volumeParameter_pos hr
  have hT := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hzc : ContinuousAt parameter uStar := by unfold parameter; fun_prop (disch := positivity)
  have hzT : Tendsto z atTop (𝓝 r) := by
    have hh := hzc.tendsto.comp hT
    rwa [parameter_volumeParameter hr] at hh
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hI : ∀ᶠ n in atTop, z n∈Icc (r/2) (2*r) :=
    (hzT.eventually (Ioo_mem_nhds (by linarith : r/2<r) (by linarith : r<2*r))).mono
      (fun _ h=>⟨h.1.le,h.2.le⟩)
  have hQ := shellTime_div_limit u hr hroot hmin
  have hEbound : ∀ᶠ n in atTop, |E n| ≤ ((4*r)^3/6)*t n := by
    filter_upwards [hI] with n hi
    have htn : 0<t n := shellTaylorTime_pos n
    have hzin : 0≤z n := by linarith [hi.1]
    have hxn : 0≤x n := by dsimp [x]; positivity
    have hxb : x n ≤ 4*r*t n := by
      dsimp [x]
      nlinarith only [mul_le_mul_of_nonneg_right hi.2 htn.le]
    have hE := exp_neg_taylor_sq hxn
    unfold E
    rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),div_le_iff₀ (pow_pos htn 2)]
    rw [abs_of_nonpos (by linarith only [hE.1])]
    have hpow := pow_le_pow_left₀ hxn hxb 3
    nlinarith only [hE.2,hpow]
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have hB : Tendsto (fun n => ((4*r)^3/6)*t n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=((4*r)^3/6))).mul ht
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hEbound) hB
  have hA : Tendsto (fun n=>2*(z n)^2) atTop (𝓝 (2*r^2)) :=
    tendsto_const_nhds.mul (hzT.pow 2)
  have hB : Tendsto (fun n=>2*((z n-r)/t n)) atTop (𝓝 (2*shiftLimit r)) :=
    tendsto_const_nhds.mul hQ
  have hAll := (hA.sub hB).add hE0
  rw [add_zero] at hAll
  apply hAll.congr'
  filter_upwards [hT.eventually (lt_mem_nhds huStar)] with n hu
  have htpos : 0<t n := shellTaylorTime_pos n
  have hR : 0<radius n (u n+1) := Real.rpow_pos_of_pos (by linarith) _
  have he : radius n (u n)/radius n (u n+1) = Real.exp (-x n) := by
    rw [radius_eq_relativeExp hu.le hu]
    have hh : -relativeLog (u n) (u n)/((n:ℝ)+1)=-x n := by
      dsimp [x,t,z,shellTaylorTime,relativeLog,parameter]
      ring
    rw [hh]
    field_simp [hR.ne']
  rw [he]
  unfold E x
  change 2*(z n)^2-2*((z n-r)/t n)+
    (Real.exp (-(2*z n*t n))-(1-2*z n*t n+(2*z n*t n)^2/2))/(t n)^2 =
    (((n:ℝ)+1)^2)*(Real.exp (-(2*z n*t n))-(1-2*r/((n:ℝ)+1)))
  dsimp [t,shellTaylorTime]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]
  ring

#print axioms shell_minimizer_radius_ratio_second_limit
/-- First-order displacement of the actual enclosed-volume parameter. -/
theorem shell_minimizer_volume_shift_limit (u : ℕ→ℝ) {r : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2)
    (hmin : ∀ᶠ n in atTop,0≤u n ∧
      ∀ v≥0,actualShellVariance n (u n)≤actualShellVariance n v) :
    Tendsto (fun n:ℕ=>((n:ℝ)+1)*(u n-volumeParameter r)) atTop
      (𝓝 ((-(2*Real.exp (2*r))/(Real.exp (2*r)-1)^2)*shiftLimit r)) := by
  let uStar := volumeParameter r
  let z : ℕ→ℝ := fun n=>parameter (u n)
  let t := shellTaylorTime
  let D := -(2*Real.exp (2*r))/(Real.exp (2*r)-1)^2
  let E : ℕ→ℝ := fun n=>(volumeParameter (z n)-uStar-D*(z n-r))/t n
  have huStar := volumeParameter_pos hr
  have hT := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hzc : ContinuousAt parameter uStar := by unfold parameter; fun_prop (disch := positivity)
  have hzT : Tendsto z atTop (𝓝 r) := by
    have hh := hzc.tendsto.comp hT
    rwa [parameter_volumeParameter hr] at hh
  have hQ := shellTime_div_limit u hr hroot hmin
  obtain ⟨A,hA,hRate⟩ := shell_minimizer_log_parameter_linear_rate u hr hroot hmin
  have hE0 : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro eps heps
    let eta := eps/(A+1)
    have heta : 0<eta := by dsimp [eta]; positivity
    obtain ⟨δ,hδ,hTaylor⟩ := derivative_local_first_taylor (volumeParameter_hasDerivAt hr) eta heta
    have hzδ : ∀ᶠ n in atTop, |z n-r|≤δ := by
      filter_upwards [(Metric.tendsto_nhds.mp hzT) δ hδ] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le
    filter_upwards [hzδ,hRate] with n hn hR
    have htpos : 0<t n := shellTaylorTime_pos n
    rw [Real.dist_eq,sub_zero]
    unfold E
    rw [abs_div,abs_of_pos htpos,div_lt_iff₀ htpos]
    have h1 := hTaylor (z n) hn
    change |volumeParameter (z n)-uStar-D*(z n-r)|≤eta*|z n-r| at h1
    have h2 : |z n-r|≤ A*t n := by
      change |z n-r|≤ A/((n:ℝ)+1) at hR
      unfold t shellTaylorTime
      rwa [mul_one_div]
    have h3 : eta*A<eps := by
      dsimp [eta]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<A+1)]
      nlinarith
    calc
      _ ≤ eta*|z n-r| := h1
      _ ≤ eta*(A*t n) := mul_le_mul_of_nonneg_left h2 heta.le
      _ < eps*t n := by
        rw [←mul_assoc]
        exact mul_lt_mul_of_pos_right h3 htpos
  have hD : Tendsto (fun n=>D*((z n-r)/t n)) atTop (𝓝 (D*shiftLimit r)) :=
    tendsto_const_nhds.mul hQ
  have hAll := hD.add hE0
  rw [add_zero] at hAll
  apply hAll.congr'
  filter_upwards [hT.eventually (lt_mem_nhds huStar)] with n hu
  have htpos : 0<t n := shellTaylorTime_pos n
  have hv : volumeParameter (z n)=u n := volumeParameter_parameter hu
  unfold E
  rw [hv]
  change D*((z n-r)/t n)+(u n-uStar-D*(z n-r))/t n =
    ((n:ℝ)+1)*(u n-uStar)
  dsimp [t,shellTaylorTime]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]
  ring

#print axioms shell_minimizer_volume_shift_limit
end VarianceRadialError
