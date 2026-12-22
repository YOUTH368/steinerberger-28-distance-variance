/- SPDX-License-Identifier: MIT -/
import ShellActualThirdResidualLipschitz
import ShellActualLinearRate
import ShellShiftPerturbation

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open ShellHighDimScalar ShellShiftPerturbation
namespace VarianceRadialError

def shiftCurvature (r : ℝ) : ℝ := (9-4*r^2)*(4*r^2-3)/(8*r^2)
def shiftSlope (r : ℝ) : ℝ := (3/2-r)*(r^2+3*r/2-43/8-129/(16*r))
def shiftLimit (r : ℝ) : ℝ := -shiftSlope r/shiftCurvature r

private def coeffPrime (z : ℝ) : ℝ := z/(Real.sinh z)^2*(2*zcoth z-3)

private theorem coeffPrime_hasDerivAt_root {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    HasDerivAt coeffPrime (shiftCurvature r) r := by
  have hs := Real.sinh_pos_iff.mpr hr
  have hsc := Real.hasDerivAt_sinh r
  have hcc := Real.hasDerivAt_cosh r
  have hz := ((hasDerivAt_id' r).mul hcc).div hsc hs.ne'
  have hz' : HasDerivAt zcoth (Real.cosh r/Real.sinh r-r/(Real.sinh r)^2) r := by
    change HasDerivAt zcoth _ r at hz
    apply hz.congr_deriv
    change ((1*Real.cosh r+r*Real.sinh r)*Real.sinh r-r*Real.cosh r*Real.cosh r)/(Real.sinh r)^2=_
    field_simp [hs.ne']
    have hh := Real.cosh_sq_sub_sinh_sq r
    nlinarith only [congrArg (fun x : ℝ=>r*x) hh]
  have hA := (hasDerivAt_id' r).div (hsc.pow 2) (pow_ne_zero _ hs.ne')
  have hB := (hz'.const_mul 2).sub_const 3
  have h := hA.mul hB
  change HasDerivAt coeffPrime _ r at h
  apply h.congr_deriv
  rw [hroot]
  simp only [show (2:ℝ)*(3/2)-3=0 by norm_num,mul_zero,zero_add]
  have hhh : r*(Real.cosh r/Real.sinh r)=3/2 := by
    rw [←mul_div_assoc]; exact hroot
  have he : 1/(Real.sinh r)^2=(Real.cosh r/Real.sinh r)^2-1 := by
    field_simp [hs.ne']
    linarith only [Real.cosh_sq_sub_sinh_sq r]
  have H := root_second_coefficient_curvature_identity hr.ne' hhh he
  unfold shiftCurvature
  change (r/(Real.sinh r)^2)*(2*(Real.cosh r/Real.sinh r-r/(Real.sinh r)^2))=_
  convert H using 1
  ring

private theorem volumeParameter_root_equation {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    r*(1+2*shiftVolume r)=3/2 := by
  let u := volumeParameter r
  let e := Real.exp r
  have hu : 0<u := volumeParameter_pos hr
  have he : 0<e := Real.exp_pos _
  have hpar := parameter_volumeParameter hr
  have hE2 : e^2=(u+1)/u := by
    dsimp [e]
    rw [pow_two,←Real.exp_add,show r+r=2*r by ring,←hpar]
    exact parameter_exp hu
  have huE : u*e^2=u+1 := by rw [hE2]; field_simp [hu.ne']
  have hS : 2*Real.sinh r=1/(u*e) := by
    rw [Real.sinh_eq,Real.exp_neg]
    change 2*((e-e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hC : 2*Real.cosh r=(2*u+1)/(u*e) := by
    rw [Real.cosh_eq,Real.exp_neg]
    change 2*((e+e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hS' : Real.sinh r=(1/(u*e))/2 := by linarith
  have hC' : Real.cosh r=((2*u+1)/(u*e))/2 := by linarith
  have hco : zcoth r=r*(1+2*u) := by
    unfold zcoth
    rw [hS',hC']
    field_simp [hu.ne',he.ne']
    ring
  change r*(1+2*u)=3/2
  exact hco.symm.trans hroot

private theorem coefficient_local_quadratic {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    ∀ eta>0,∃ delta>0,∀ y, |y-r| ≤ delta →
      |coefficient y-coefficient r-(shiftCurvature r/2)*(y-r)^2| ≤ eta*(y-r)^2 := by
  have h0 : coeffPrime r=0 := by unfold coeffPrime; rw [hroot]; ring
  have hd : HasDerivAt coeffPrime (2*(shiftCurvature r/2)) r := by
    have h := coeffPrime_hasDerivAt_root hr hroot
    rw [show 2*(shiftCurvature r/2)=shiftCurvature r by ring]
    exact h
  have hnear : ∃ δ>0, ∀ y, |y-r| ≤ δ → HasDerivAt coefficient (coeffPrime y) y := by
    refine ⟨r/2,by positivity,?_⟩
    intro y hy
    have hy0 : 0<y := by linarith [(abs_le.mp hy).1]
    exact coefficient_hasDerivAt hy0
  exact derivative_local_second_taylor h0 hd hnear

private theorem shiftB_eq_actual_third_coeff {z : ℝ} (hz : 0<z) :
    transferUnscaledThird (shellLogMoment 1 0 (volumeParameter z))
      (shellLogMoment 2 0 (volumeParameter z))
      (shellLogMoment 3 0 (volumeParameter z)) (Real.log (volumeParameter z+1)) = shiftB z := by
  let u := volumeParameter z
  have hu : 0<u := volumeParameter_pos hz
  have hpar := parameter_volumeParameter hz
  have hZ : Real.log ((u+1)/u)=2*z := by unfold parameter at hpar; linarith only [hpar]
  have hj : (∫ v in u..u+1,relativeLog u v)=shiftJ1 z := by
    rw [relativeLog_first_closed hu,hZ]
    unfold shiftJ1 shiftQ shiftVolume
    dsimp [u,volumeParameter]
    ring
  have hk : (∫ v in u..u+1,relativeLog u v^2)=shiftJ2 z := by
    rw [relativeLog_second_closed hu,hZ]
    unfold shiftJ2 shiftQ shiftVolume
    dsimp [u,volumeParameter]
    ring
  have hm : (∫ v in u..u+1,relativeLog u v^3)=shiftJ3 z := by
    have hrec := relativeLog_moment_rec hu 2
    norm_num at hrec
    rw [hrec,hk,show relativeLog u u=Real.log ((u+1)/u) from rfl,hZ]
    unfold shiftJ3 shiftQ shiftVolume
    dsimp [u,volumeParameter]
    ring
  unfold shellLogMoment
  simp only [pow_one]
  change transferUnscaledThird (∫ v in u..u+1,relativeLog u v)
    (∫ v in u..u+1,relativeLog u v^2) (∫ v in u..u+1,relativeLog u v^3) (Real.log (u+1))=_
  rw [hj,hk,hm]
  have he : Real.log (u+1)=shiftL z := by unfold shiftL shiftVolume; dsimp [u,volumeParameter]; congr 1; ring
  rw [he]
  unfold transferUnscaledThird transferVarianceThird transferVarianceSecond shiftB shiftC3 shiftC2
  ring

private theorem shellThirdResidual_eq_z {n : ℕ} {z : ℝ} (hz : 0<z) :
    remainder (fun n z=>actualShellVariance n (volumeParameter z)) shellTaylorTime coefficient shiftB n z=
      shellThirdVarianceResidual n (volumeParameter z)+shellTaylorTime n/2 := by
  let u := volumeParameter z
  have hu := volumeParameter_pos hz
  have hc : actualHighDimCoefficient u=coefficient z := by
    rw [actualHighDimCoefficient_eq_volume hu,volumeCoefficient_eq_coefficient hu]
    rw [parameter_volumeParameter hz]
  have hb := shiftB_eq_actual_third_coeff hz
  unfold remainder shellThirdVarianceResidual
  dsimp only
  change actualShellVariance n u-((shellTaylorTime n)^2*coefficient z+(shellTaylorTime n)^3*shiftB z)=_
  rw [hc]
  change _=actualShellVariance n u-(shellTaylorTime n/2+(shellTaylorTime n)^2*coefficient z+
    (shellTaylorTime n)^3*transferUnscaledThird (shellLogMoment 1 n u) (shellLogMoment 2 n u)
      (shellLogMoment 3 n u) (Real.log (u+1)))+shellTaylorTime n/2
  have hb' : transferUnscaledThird (shellLogMoment 1 n u) (shellLogMoment 2 n u) (shellLogMoment 3 n u)
    (Real.log (u+1))=shiftB z := hb
  rw [hb']
  ring

private theorem volumeParameter_pair_lipschitz {r : ℝ} (hr : 0<r) :
    ∃ B>0,∀ z∈Icc (r/2) (2*r),∀ w∈Icc (r/2) (2*r),
      |volumeParameter z-volumeParameter w| ≤ B*|z-w| := by
  let I := Icc (r/2) (2*r)
  let D (z : ℝ) := -(2*Real.exp (2*z))/(Real.exp (2*z)-1)^2
  have hrI : r∈I := ⟨by linarith,by linarith⟩
  have hpos (z : ℝ) (hz : z∈I) : 0<z := by linarith [hz.1]
  have hc : ContinuousOn (fun z=>|D z|) I := by
    intro z hz
    have hden : Real.exp (2*z)-1≠0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [hpos z hz]))).ne'
    have hh : ContinuousAt D z := by
      unfold D
      fun_prop (disch := exact pow_ne_zero _ hden)
    exact hh.abs.continuousWithinAt
  obtain ⟨q,hq,hMax⟩ := (isCompact_Icc : IsCompact I).exists_isMaxOn ⟨r,hrI⟩ hc
  let B := |D q|+1
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro z hz w hw
  have hDiff (x : ℝ) (hx : x∈I) : DifferentiableAt ℝ volumeParameter x :=
    (volumeParameter_hasDerivAt (hpos x hx)).differentiableAt
  have hBound (x : ℝ) (hx : x∈I) : ‖deriv volumeParameter x‖ ≤ B := by
    rw [(volumeParameter_hasDerivAt (hpos x hx)).deriv,Real.norm_eq_abs]
    change |D x| ≤ |D q|+1
    exact (hMax hx).trans (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hDiff hBound (convex_Icc _ _) hw hz
  simpa only [Real.norm_eq_abs] using h

/-- Exact minimizing shells have an explicit second-order displacement
of the logarithmic radius ratio. This discharges the conditional shift
comparison with the actual fourth-order Lipschitz remainder. -/
theorem shell_minimizer_log_shift_limit (u : ℕ→ℝ) {r : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2)
    (hmin : ∀ᶠ n in atTop,0 ≤ u n ∧
      ∀ v ≥ 0,actualShellVariance n (u n) ≤ actualShellVariance n v) :
    Tendsto (fun n : ℕ =>((n:ℝ)+1)*(parameter (u n)-r)) atTop (𝓝 (shiftLimit r)) := by
  let z : ℕ→ℝ := fun n=>parameter (u n)
  let t := shellTaylorTime
  let a := shiftCurvature r/2
  let beta := shiftSlope r
  let h := -beta/(2*a)
  let y : ℕ→ℝ := fun n=>r+h*t n
  let uStar := volumeParameter r
  have huStar := volumeParameter_pos hr
  have hr1 : 1<r := by
    by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show r∈Ioi 0 from hr) (show (1:ℝ)∈Ioi 0 by norm_num) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_one_lt) h
  have hr2 : r<3/2 := by
    by_contra! hh
    have h := zcoth_strictMono.monotoneOn (show (3/2:ℝ)∈Ioi 0 by norm_num) (show r∈Ioi 0 from hr) hh
    rw [hroot] at h
    exact (not_le_of_gt zcoth_three_halves_gt) h
  have ha : 0<a := div_pos (root_second_coefficient_curvature_pos hr1 hr2) (by norm_num)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos : ∀ᶠ n in atTop,0<t n := Filter.Eventually.of_forall shellTaylorTime_pos
  obtain ⟨B,hB,hRate⟩ := shell_minimizer_log_parameter_linear_rate u hr hroot hmin
  have hx : ∀ᶠ n in atTop, |z n-r| ≤ B*t n := by
    filter_upwards [hRate] with n hn
    change |parameter (u n)-r| ≤ B*shellTaylorTime n
    unfold shellTaylorTime
    rwa [mul_one_div]
  have hT := shell_minimizer_parameter_tendsto u hr hroot hmin
  have hposu : ∀ᶠ n in atTop,0<u n := hT.eventually (lt_mem_nhds huStar)
  have hcont : ContinuousAt parameter uStar := by unfold parameter; fun_prop (disch := positivity)
  have hzT : Tendsto z atTop (𝓝 r) := by
    have hh := hcont.tendsto.comp hT
    rwa [parameter_volumeParameter hr] at hh
  have hyT : Tendsto y atTop (𝓝 r) := by
    have hh : Tendsto (fun n=>h*t n) atTop (𝓝 (h*0)) := tendsto_const_nhds.mul ht
    have hh' : Tendsto (fun n=>r+h*t n) atTop (𝓝 (r+h*0)) := tendsto_const_nhds.add hh
    simpa [y] using hh'
  have hzI : ∀ᶠ n in atTop,z n∈Icc (r/2) (2*r) :=
    (hzT.eventually (Ioo_mem_nhds (by linarith : r/2<r) (by linarith : r<2*r))).mono
      (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
  have hyI : ∀ᶠ n in atTop,y n∈Icc (r/2) (2*r) :=
    (hyT.eventually (Ioo_mem_nhds (by linarith : r/2<r) (by linarith : r<2*r))).mono
      (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
  have hvc : ContinuousAt volumeParameter r := (volumeParameter_hasDerivAt hr).continuousAt
  have hzuT : Tendsto (fun n=>volumeParameter (z n)) atTop (𝓝 uStar) := hvc.tendsto.comp hzT
  have hyuT : Tendsto (fun n=>volumeParameter (y n)) atTop (𝓝 uStar) := hvc.tendsto.comp hyT
  have hzuI : ∀ᶠ n in atTop, volumeParameter (z n)∈Icc (uStar/2) (2*uStar) :=
    (hzuT.eventually (Ioo_mem_nhds (by linarith : uStar/2<uStar) (by linarith : uStar<2*uStar))).mono
      (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
  have hyuI : ∀ᶠ n in atTop, volumeParameter (y n)∈Icc (uStar/2) (2*uStar) :=
    (hyuT.eventually (Ioo_mem_nhds (by linarith : uStar/2<uStar) (by linarith : uStar<2*uStar))).mono
      (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
  have hcomp : ∀ᶠ n in atTop,actualShellVariance n (volumeParameter (z n)) ≤ 
      actualShellVariance n (volumeParameter (y n)) := by
    filter_upwards [hmin,hposu,hyI] with n hn hpu hy
    have hy0 : 0<y n := by linarith [hy.1]
    change actualShellVariance n (volumeParameter (parameter (u n))) ≤ _
    rw [volumeParameter_parameter hpu]
    exact hn.2 _ (volumeParameter_pos hy0).le
  obtain ⟨K,hK,N,hLip⟩ := actualShellThirdVarianceResidual_lipschitz_compact
    (ε:=uStar/2) (U:=2*uStar) (by positivity) (by linarith)
  obtain ⟨P,hP,hMap⟩ := volumeParameter_pair_lipschitz hr
  have hRem : ∀ᶠ n in atTop,
      |remainder (fun n z=>actualShellVariance n (volumeParameter z)) t coefficient shiftB n (z n)-
       remainder (fun n z=>actualShellVariance n (volumeParameter z)) t coefficient shiftB n (y n)| ≤ 
      (K*P)*(t n)^4*|z n-y n| := by
    filter_upwards [eventually_ge_atTop N,hzI,hyI,hzuI,hyuI] with n hn hz hy hzu hyu
    have hz0 : 0<z n := by linarith [hz.1]
    have hy0 : 0<y n := by linarith [hy.1]
    rw [shellThirdResidual_eq_z hz0,shellThirdResidual_eq_z hy0,show
      shellThirdVarianceResidual n (volumeParameter (z n))+t n/2-
        (shellThirdVarianceResidual n (volumeParameter (y n))+t n/2)=
        shellThirdVarianceResidual n (volumeParameter (z n))-
          shellThirdVarianceResidual n (volumeParameter (y n)) by ring]
    have h1 := hLip n hn _ hzu _ hyu
    have h2 := hMap _ hz _ hy
    have hh := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K*(t n)^4 by positivity)
    exact h1.trans (by linarith only [hh])
  have hc := coefficient_local_quadratic hr hroot
  have hb := derivative_local_first_taylor (shiftB_hasDerivAt_stationary hr (volumeParameter_root_equation hr hroot))
  have hResult := minimizer_shift_of_local_remainder (t:=t) (x:=z)
    (V:=fun n z=>actualShellVariance n (volumeParameter z)) (c:=coefficient) (b:=shiftB)
    (r:=r) (a:=a) (beta:=beta) (B:=B) (K:=K*P)
    ha hB.le (by positivity) ht htpos hx hc hb hcomp hRem
  have he : h=shiftLimit r := by unfold h a beta shiftLimit; rw [show 2*(shiftCurvature r/2)=shiftCurvature r by ring]
  change Tendsto (fun n=>(z n-r)/t n) atTop (𝓝 h) at hResult
  rw [he] at hResult
  simpa [z,t,shellTaylorTime,div_eq_mul_inv,mul_comm] using hResult

#print axioms shell_minimizer_log_shift_limit
end VarianceRadialError
