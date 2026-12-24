/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessMomentError
import OutwardPolarIntegralData
import ConeCalibrationProfileRigidity
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory intervalIntegral
open scoped InnerProductSpace Topology ENNReal Interval
namespace OutwardTopGraph

private theorem integral_zero_pow (X:ℝ) (k:ℕ) :
    (∫ t:ℝ in (0:ℝ)..X,t^k)=X^(k+1)/((k:ℝ)+1) := by
  rw [integral_pow]
  simp

private theorem integral_zero_const_pow (X a:ℝ) (k:ℕ) :
    (∫ t:ℝ in (0:ℝ)..X,a*t^k)=a*X^(k+1)/((k:ℝ)+1) := by
  rw [intervalIntegral.integral_const_mul,integral_zero_pow]
  ring

/-- Primitive of the actual radial polynomial on its varying radius. -/
theorem cone_radial_polynomial_integral (c X:ℝ) (k:ℕ) :
    (∫ t:ℝ in (0:ℝ)..X,coneRadialPolynomial c t*t^k) =
      X^(k+1)/((k:ℝ)+1)-2*c*X^(k+2)/((k:ℝ)+2)+
      (c^2+1)*X^(k+3)/((k:ℝ)+3)-c*X^(k+4)/((k:ℝ)+4)+
      (1/4:ℝ)*X^(k+5)/((k:ℝ)+5) := by
  have heq (t:ℝ) : coneRadialPolynomial c t*t^k =
      t^k+(-2*c)*t^(k+1)+(c^2+1)*t^(k+2)+(-c)*t^(k+3)+(1/4:ℝ)*t^(k+4) := by
    unfold coneRadialPolynomial
    simp only [pow_add,pow_one]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_zero_pow,integral_zero_const_pow,integral_zero_const_pow,integral_zero_const_pow,integral_zero_const_pow]
  push_cast
  ring

theorem cone_radial_polynomial_integral_continuous (c:ℝ) (k:ℕ) :
    Continuous (fun X:ℝ=>∫ t:ℝ in (0:ℝ)..X,coneRadialPolynomial c t*t^k) := by
  simp_rw [cone_radial_polynomial_integral]
  fun_prop

/-- Exact value of the limiting calibrated radial polynomial. -/
theorem calibrated_radial_polynomial_integral (k:ℕ) (U:ℝ) (hU:0<U)
    (hcal: U^2/2=ConeCalibration.b ((k:ℝ)+1)) :
    let c := (1+U^2/2)/U
    (∫ t:ℝ in (0:ℝ)..U,coneRadialPolynomial c t*t^k) =
      (8/(((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)))*U^(k+1) := by
  dsimp only
  let c := (1+U^2/2)/U
  let f := fun t:ℝ=>coneRadialPolynomial c t*t^k
  have hsub := intervalIntegral.smul_integral_comp_mul_left
      (a:=(0:ℝ)) (b:=(1:ℝ)) f U
  simp only [mul_zero,mul_one,smul_eq_mul] at hsub
  have hEq (t:ℝ) : f (U*t)=U^k*((ConeCalibration.g ((k:ℝ)+1) t)^2*t^k) := by
    unfold f coneRadialPolynomial ConeCalibration.g c
    have hcoef : (1+U^2/2)/U*(U*t)=(1+U^2/2)*t := by field_simp
    rw [hcoef,show (U*t)^2/2=U^2/2*t^2 by ring,hcal,mul_pow]
    ring
  simp_rw [hEq] at hsub
  rw [intervalIntegral.integral_const_mul,ConeCalibration.actual_calibration_square] at hsub
  change (∫ t:ℝ in (0:ℝ)..U,f t)=_
  rw [←hsub,pow_succ]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- True product Haar horizontal radial polynomial integral, reduced to the
one-dimensional radial primitive by actual polar decomposition. -/
theorem cone_radial_polynomial_haar (c X:ℝ) (hX:0≤X) (hm:0<Module.finrank ℝ E) :
    (∫ y:E in closedBall 0 X,coneRadialPolynomial c ‖y‖) =
      ((Module.finrank ℝ E:ℝ)*(volume:Measure E).real (closedBall (0:E) 1))*
      (∫ t:ℝ in (0:ℝ)..X,coneRadialPolynomial c t*t^(Module.finrank ℝ E-1)) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  let m := Module.finrank ℝ E
  let k := m-1
  let f : E→ℝ := fun y=>coneRadialPolynomial c ‖y‖
  have hf : IntegrableOn f (closedBall 0 X) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold f coneRadialPolynomial; fun_prop)
  obtain ⟨_,hEq⟩ := setIntegral_closedBall_polar_data volume f hX hf
  have hRay (θ:sphere (0:E) 1) :
      (∫ t:ℝ in (0:ℝ)..X,t^k*f (t•(θ:E))) =
        ∫ t:ℝ in (0:ℝ)..X,coneRadialPolynomial c t*t^k := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0≤t := by rw [uIcc_of_le hX] at ht; exact ht.1
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    change t^k*coneRadialPolynomial c ‖t•(θ:E)‖=coneRadialPolynomial c t*t^k
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,hθ,mul_one,mul_comm]
  change (∫ y:E in closedBall 0 X,f y)=_
  change (∫ x:E in closedBall 0 X,f x)=∫ θ:sphere (0:E) 1,(∫ t:ℝ in (0:ℝ)..X,t^k*f (t•(θ:E))) ∂(volume:Measure E).toSphere at hEq
  rw [hEq]
  simp_rw [hRay]
  rw [MeasureTheory.integral_const,smul_eq_mul,Measure.toSphere_real_apply_univ,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0:E) 1]

end OutwardTopGraph
#print axioms OutwardTopGraph.cone_radial_polynomial_integral
#print axioms OutwardTopGraph.calibrated_radial_polynomial_integral
#print axioms OutwardTopGraph.cone_radial_polynomial_haar
