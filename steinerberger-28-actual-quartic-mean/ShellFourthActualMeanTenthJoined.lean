import ActualAngleCubicVariance
import AngularQuarticMoments
import ShellFourthAbstractMeanRefined
import ShellGlobalThirdIntegral

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory
namespace SphereEvenMoment
theorem normalized_ten {n : ℕ} (hn : 2  ≤  n) {c : ℝ}
    (hc : c * weighted n 0 = 1) :
    c * weighted n 10 = 945/((n+1:ℝ)*(n+3)*(n+5)*(n+7)*(n+9)) := by
  have h := weighted_recurrence hn 8
  norm_num at h
  have h' := congrArg (fun z : ℝ => c * z) h
  have h8 := normalized_eight hn hc
  have he : (c * weighted n 10)*(n+9:ℝ) = 945/((n+1:ℝ)*(n+3)*(n+5)*(n+7)) := by
    rw [show (945:ℝ)/((n+1)*(n+3)*(n+5)*(n+7)) =
       9*(105/((n+1)*(n+3)*(n+5)*(n+7))) by ring, ← h8]
    nlinarith only [h']
  apply (eq_div_iff (by positivity : (n+1:ℝ)*(n+3)*(n+5)*(n+7)*(n+9) ≠ 0)).2
  calc
    _ = ((c * weighted n 10)*(n+9:ℝ))*((n+1:ℝ)*(n+3)*(n+5)*(n+7)) := by ring
    _ = 945 := by rw [he]; field_simp


#print axioms normalized_ten
end SphereEvenMoment

open Set Metric DistanceVariancePolar VarianceSphereHeight
namespace ActualSphereAngle
theorem angleLaw_tenth {n : ℕ} (hn : 2  ≤  n) :
    (∫ x : ℝ, x^10 ∂angleLaw n) = 945/((n+1:ℝ)*(n+3)*(n+5)*(n+7)*(n+9)) := by
  let _ : IsProbabilityMeasure (sphereAmbientLaw (Space n)) := sphereAmbientLaw_probability _
  have hc : sphereHeightConstant n * SphereEvenMoment.weighted n 0 = 1 := by
    have h := sphere_height_monomial hn 0
    change (∫ x : Space n, x.snd^0 ∂sphereAmbientLaw (Space n)) =
      sphereHeightConstant n * SphereEvenMoment.weighted n 0 at h
    simpa only [pow_zero, MeasureTheory.integral_const, probReal_univ, one_smul] using h.symm
  rw [angleLaw_moment_eq_height]
  change (∫ x : Space n, x.snd^10 ∂sphereAmbientLaw (Space n)) = _
  rw [sphere_height_monomial hn 10]
  exact SphereEvenMoment.normalized_ten hn hc

#print axioms angleLaw_tenth
end ActualSphereAngle
end

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open ShellMeanTaylor ShellMeanAngular ShellMeanProduct
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open VarianceRadialError VarianceAngularDerivative ShellMeanRadialDerivative ShellMeanWindow
open ShellVarianceFourth
namespace ShellMeanThird

/-- Actual shifted kernel expressed by its true angular mean factor. -/
private theorem shiftedActualKernel_eq_angular_factor_for_bridge {n : ℕ} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0<u+v) (hw : 0<u+w) :
    let t : ℝ := 1/((n:ℝ)+1)
    let a := t*shiftedLog u v
    let b := t*shiftedLog u w
    shiftedActualKernel n u (v,w)=zeroAngle a b*
      (∫ c,Real.sqrt (1-sechArg (b-a)*c) ∂ActualSphereAngle.angleLaw n) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let a := t*shiftedLog u v
  let b := t*shiftedLog u w
  have hd : 0<d := by dsimp [d]; positivity
  have hEq := shell_actual_kernel_normalized_residual (n:=n) hu hv hw
  change shiftedActualKernel n u (v,w)=quadraticKernel t a b+fullMeanResidual n a b at hEq
  have hc : contrast a b=(sechArg (b-a))^2 := by
    rw [contrast_eq_exp_ratio_sq,ratio_exp_eq_inv_cosh]
    unfold sechArg
    congr 3
    ring
  have hcubic : cubicFactor t (contrast a b)=cubic d (sechArg (b-a)) := by
    rw [hc]
    exact cubicFactor_recip_eq hd
  rw [hEq]
  unfold fullMeanResidual kernelResidual cubicKernel angularCorrection angularError
  rw [hcubic]
  ring

/-- Geometric identification of the abstract kernel and actual shifted kernel. -/
theorem shiftedActualKernel_eq_abstract_fourth_kernel {n : ℕ} {u v w : ℝ}
    (hu : 0≤u) (hv : 0<u+v) (hw : 0<u+w) :
    let t := 1/((n:ℝ)+1)
    shiftedActualKernel n u (v,w)=abstractKernel (ActualSphereAngle.angleLaw n)
      (t*shiftedLog u v) (t*shiftedLog u w) := by
  simpa only [abstractKernel,zeroAngle,sechGeneric,sechArg] using
    shiftedActualKernel_eq_angular_factor_for_bridge (n:=n) hu hv hw

/-- Actual normalized mean-distance fourth expansion, now obtained from
the independently specified abstract angle-radial kernel. Uniform all u≥0. -/
theorem shell_normalized_actual_mean_fourth_taylor_all (n : ℕ) (hn : 2≤n)
    (u : ℝ) (hu : 0≤u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ=>∫ v in u..u+1,relativeLog u v^k
    let μ := volumeShellMeasure (Space n) u (u+1)
    |innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1))-
      (1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
        t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024)+
        t^4*mean4 (j 1) (j 2) (j 3) (j 4))|≤1160*1631*t^5 := by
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
  have h := abstract_normalized_mean_fourth μ ν L hd hd1
    (ActualSphereAngle.ae_angleLaw_le_one n) hsym h₂
    (by dsimp [d,μ]; rwa [e₂])
    (by dsimp [d,μ]; rwa [e₂,e₄])
    (by dsimp [d,μ]; rwa [e₂,e₄,e₆])
    (by dsimp [d,μ]; rwa [e₂,e₄,e₆,e₈]) hL hI hJ hF
  dsimp only at h
  have hE : (∫ p,F p ∂ν.prod ν)=(∫ p,shiftedActualKernel n u p ∂ν.prod ν) :=
    integral_congr_ae hEq
  change |(∫ p,F p ∂ν.prod ν)-_|≤_ at h
  rw [hE,←normalizedActualMean_eq_unitWindow (n:=n) hu] at h
  simpa only [L,ν,unitWindow_shiftedLog_moment] using h

#print axioms shiftedActualKernel_eq_abstract_fourth_kernel
#print axioms shell_normalized_actual_mean_fourth_taylor_all
end ShellMeanThird
end
