/- SPDX-License-Identifier: MIT -/
import ShellFourthActualMeanTenthJoined
import ShellActualSecondFourthTaylorBridge
import ShellFourthAbstractVariance
import ShellVarianceLocalization
import ShellFourthRadiusBoundGeneric
import ShellHighDimCoefficient
import ShellThirdVarianceAlgebra
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanThird ShellVarianceFourth
namespace VarianceRadialError

/-- Actual normalized pair-distance variance through fourth order,
uniform over every nonnegative inner-volume parameter, including the ball.
The proof identifies the actual moment laws with the independently
verified abstract angular-radial normalized variance model. -/
theorem shell_normalized_actual_variance_fourth_taylor_all
    (n : ℕ) (hn : 2≤n) (u : ℝ) (hu : 0≤u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ=>∫ v in u..u+1,relativeLog u v^k
    let K : ℝ := 1160*1631+132
    |actualShellVariance n u/(radius n (u+1))^2-
      (t/2+variance2 (j 1) (j 2)*t^2+
        variance3 (j 1) (j 2) (j 3)*t^3+
        variance4 (j 1) (j 2) (j 3) (j 4)*t^4)|≤44*K^2*t^5 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let μ := ActualSphereAngle.angleLaw n
  let _ := ActualSphereAngle.angleLaw_probability n
  let ν := VarianceRadialError.unitWindow
  let L := shiftedLog u
  let F (p : ℝ×ℝ) := abstractKernel μ (t*L p.1) (t*L p.2)
  have hd : 0<d := by dsimp [d]; positivity
  have hd1 : 1≤d := by dsimp [d]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hsym : MeasurePreserving (fun x : ℝ=>-x) μ μ :=
    ⟨measurable_neg,ActualSphereAngle.angleLaw_symmetric n⟩
  obtain ⟨h₂,h₄,h₆⟩ := ActualSphereAngle.angleLaw_two_four_six hn
  have h₈ := ActualSphereAngle.angleLaw_eighth hn
  have h₁₀ := ActualSphereAngle.angleLaw_tenth hn
  have e₂ : (n:ℝ)+1+2=(n:ℝ)+3 := by ring
  have e₄ : (n:ℝ)+1+4=(n:ℝ)+5 := by ring
  have e₆ : (n:ℝ)+1+6=(n:ℝ)+7 := by ring
  have e₈ : (n:ℝ)+1+8=(n:ℝ)+9 := by ring
  have hL : ∀ᵐ v ∂ν, 0≤L v := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with v hv
    have hv' : v∈Ioc (0:ℝ) 1 := by simpa using hv
    exact relativeLog_nonneg hu ⟨by linarith [hv'.1],by linarith [hv'.2]⟩
  have hI (k : ℕ) : Integrable (fun v=>L v^k) ν := unitWindow_shiftedLog_integrable_all hu k
  have hJ (k : ℕ) : (∫ v,L v^k ∂ν)≤(k.factorial:ℝ) := by
    change (∫ v,shiftedLog u v^k ∂VarianceRadialError.unitWindow)≤_
    rw [unitWindow_shiftedLog_moment]
    exact (relativeLog_moment_bounds hu k).2
  have hEq : F =ᵐ[ν.prod ν] shiftedActualKernel n u := by
    filter_upwards [unitWindow_prod_mem] with p hp
    have hv : 0<u+p.1 := by linarith [hp.1.1]
    have hw : 0<u+p.2 := by linarith [hp.2.1]
    exact (shiftedActualKernel_eq_abstract_fourth_kernel (n:=n) hu hv hw).symm
  have hF : Integrable F (ν.prod ν) := (shiftedActualKernel_integrable n u).congr hEq.symm
  have hLm : Measurable L := by unfold L shiftedLog relativeLog; fun_prop
  have h := abstract_normalized_variance_fourth μ ν L hd hd1
    (ActualSphereAngle.ae_angleLaw_le_one n) hsym h₂
    (by dsimp [d,μ]; rwa [e₂])
    (by dsimp [d,μ]; rwa [e₂,e₄])
    (by dsimp [d,μ]; rwa [e₂,e₄,e₆])
    (by dsimp [d,μ]; rwa [e₂,e₄,e₆,e₈]) hLm hL hI hJ hF
  dsimp only at h
  let dμ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let M := innerSpaceMean dμ dμ/(Real.sqrt 2*R)
  let S := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂dμ.prod dμ)/(2*R^2)
  have hM : (∫ p,F p ∂ν.prod ν)=M := by
    have hE : (∫ p,F p ∂ν.prod ν)=(∫ p,shiftedActualKernel n u p ∂ν.prod ν) :=
      integral_congr_ae hEq
    rw [hE,←normalizedActualMean_eq_unitWindow (n:=n) hu]
  have hS : (∫ v,Real.exp (-(2*(t*L v))) ∂ν)=S := by
    change (∫ v,Real.exp (-(2*(t*relativeLog u (u+v)))) ∂unitWindow)=_
    rw [unitWindow_integral_shift u (fun v=>Real.exp (-(2*(t*relativeLog u v))))]
    have hU : 0<u+1 := by linarith
    have hR : R^2=(u+1)^(2/((n:ℝ)+1)) := by
      change ((u+1)^(((n:ℝ)+1)⁻¹))^2=_
      rw [←Real.rpow_mul_natCast hU.le]
      congr 1
      push_cast
      ring
    have heq : (fun v=>Real.exp (-(2*(t*relativeLog u v))))=
        fun v=>Real.exp (-(2/((n:ℝ)+1))*relativeLog u v) := by
      funext v
      unfold t d
      congr 1
      ring
    rw [heq,relativeLog_exp_integral_eq_rpow hu (by positivity)]
    unfold S dμ
    rw [shell_pair_second_moment (n:=n) hu,hR]
    field_simp [show (u+1)^(2/((n:ℝ)+1)) ≠ 0 from (Real.rpow_pos_of_pos hU _).ne']
  have hR : 0<R := Real.rpow_pos_of_pos (by linarith) _
  have hV : actualShellVariance n u/R^2=2*S-2*M^2 := by
    unfold actualShellVariance pairDistanceVariance S M
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    field_simp [hR.ne']
    rfl
  change |2*(∫ v,Real.exp (-(2*(t*L v))) ∂ν)-2*(∫ p,F p ∂ν.prod ν)^2-_|≤_ at h
  rw [hS,hM,←hV] at h
  simpa only [L,ν,unitWindow_shiftedLog_moment] using h

/-- Removal of the radius normalization for actual shell variance,
with a finite uniform compact-volume remainder. -/
theorem shell_unnormalized_actual_variance_fourth_taylor
    (n : ℕ) (hn : 2≤n) (u U : ℝ) (hu : 0≤u)
    (hAU : Real.log (u+1)≤U)
    (hsmall : 2*(1/((n:ℝ)+1))*U≤1) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ=>∫ v in u..u+1,relativeLog u v^k
    let A := Real.log (u+1)
    let K := 44*(1160*1631+132)^2+48*U^4+U+100
    |actualShellVariance n u-
      (t/2+t^2*actualHighDimCoefficient u+
        t^3*ShellVarianceThird.unscaledThirdCoeff (j 1) (j 2) (j 3) A+
        t^4*unscaled4 (j 1) (j 2) (j 3) (j 4) A)|≤20*K^4*t^5 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let j (k : ℕ) := ∫ v in u..u+1,relativeLog u v^k
  let A := Real.log (u+1)
  let R := radius n (u+1)
  let V := actualShellVariance n u/R^2
  let C2 := variance2 (j 1) (j 2)
  let C3 := variance3 (j 1) (j 2) (j 3)
  let C4 := variance4 (j 1) (j 2) (j 3) (j 4)
  let K0 : ℝ := 1160*1631+132
  let K := 44*K0^2+48*U^4+U+100
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0≤t := by positivity
  have ht1 : t≤1 := by dsimp [t,d]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hA : 0≤A := Real.log_nonneg (by linarith)
  have hU : 0≤U := hA.trans hAU
  have hR : 0<R := Real.rpow_pos_of_pos (by linarith) _
  have hj1 : 0≤j 1 ∧ j 1≤1 := by simpa only [j,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hu 1
  have hj2 : 0≤j 2 ∧ j 2≤2 := by simpa [j,Nat.factorial_succ] using relativeLog_moment_bounds hu 2
  have hj3 : 0≤j 3 ∧ j 3≤6 := by simpa [j,Nat.factorial_succ] using relativeLog_moment_bounds hu 3
  have hj4 : 0≤j 4 ∧ j 4≤24 := by simpa [j,Nat.factorial_succ] using relativeLog_moment_bounds hu 4
  obtain ⟨_,_,_,_,hC2,hC3,hC4⟩ := fourth_coefficient_bounds hj1 hj2 hj3 hj4
  have hV := shell_normalized_actual_variance_fourth_taylor_all n hn u hu
  have hKB : 44*K0^2≤K := by dsimp [K]; linarith [show 0≤48*U^4 by positivity]
  have hKexp : 48*U^4≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity]
  have hKU : U≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity,show 0≤48*U^4 by positivity]
  have hK100 : 100≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity,show 0≤48*U^4 by positivity]
  have hV' : |V-(t/2+C2*t^2+C3*t^3+C4*t^4)|≤K*t^5 :=
    hV.trans (mul_le_mul_of_nonneg_right hKB (pow_nonneg ht 5))
  have hRad : R^2=Real.exp (2*t*A) := by
    change ((u+1)^d⁻¹)^2=_
    rw [←Real.rpow_mul_natCast (show 0≤u+1 by linarith),Real.rpow_def_of_pos (show 0<u+1 by linarith)]
    congr 1
    dsimp [t,A]
    ring
  obtain ⟨hExp,hExp4⟩ := radius_squared_fourth_bound ht hA hAU hsmall
  rw [←hRad] at hExp hExp4
  have h := unscaled_variance_fourth_remainder ht ht1 (show 1≤K by linarith)
    (show |A|≤K by rw [abs_of_nonneg hA]; exact hAU.trans hKU)
    (hC2.trans hK100) (hC3.trans hK100) (hC4.trans hK100) (hExp.trans (by linarith only [hK100]))
    (hExp4.trans (mul_le_mul_of_nonneg_right hKexp (pow_nonneg ht 4))) hV'
  have hRR : R^2*V=actualShellVariance n u := by dsimp [V]; field_simp [hR.ne']
  rw [hRR] at h
  have hcoef2 : C2+A=actualHighDimCoefficient u := by
    unfold C2 variance2 actualHighDimCoefficient j A
    simp only [pow_one]
    ring
  have hcoef3 : C3+2*A*C2+A^2=ShellVarianceThird.unscaledThirdCoeff (j 1) (j 2) (j 3) A := rfl
  have hcoef4 : C4+2*A*C3+2*A^2*C2+(2/3)*A^3=unscaled4 (j 1) (j 2) (j 3) (j 4) A := rfl
  rw [hcoef2,hcoef3,hcoef4] at h
  change |actualShellVariance n u-(t/2+t^2*actualHighDimCoefficient u+
    t^3*ShellVarianceThird.unscaledThirdCoeff (j 1) (j 2) (j 3) A+
    t^4*unscaled4 (j 1) (j 2) (j 3) (j 4) A)|≤20*K^4*t^5
  rw [show t/2+actualHighDimCoefficient u*t^2+
      ShellVarianceThird.unscaledThirdCoeff (j 1) (j 2) (j 3) A*t^3+
      unscaled4 (j 1) (j 2) (j 3) (j 4) A*t^4=
    t/2+t^2*actualHighDimCoefficient u+t^3*ShellVarianceThird.unscaledThirdCoeff (j 1) (j 2) (j 3) A+
      t^4*unscaled4 (j 1) (j 2) (j 3) (j 4) A by ring] at h
  exact h

#print axioms shell_normalized_actual_variance_fourth_taylor_all
#print axioms shell_unnormalized_actual_variance_fourth_taylor
end VarianceRadialError
