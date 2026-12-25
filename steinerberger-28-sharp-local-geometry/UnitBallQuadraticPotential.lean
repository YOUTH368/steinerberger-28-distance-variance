/- SPDX-License-Identifier: MIT -/
import UnitBallInverseDistance
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integrated quadratic remainder in dimension at least two. -/
theorem actual_ball_potential_quadratic_remainder
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1) (s:ℝ) :
    |VarianceCut.distancePotential (unitBallProb:Measure E) ((1+s)•e)-
      VarianceCut.distancePotential (unitBallProb:Measure E) e-
      s*(∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E))|
      ≤(5/2)*s^2 := by
  let β := (unitBallProb:Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let F := fun y:E=>distanceKernelRemainder (e-y) e s
  let f := fun y:E=>⟪e-y,e⟫/‖e-y‖
  let g := fun y:E=>(s^2/2)*‖e-y‖⁻¹
  have hβ₁ : Integrable (fun x:E=>‖x‖) β :=
    (normalizedVolume_bounded_norm_moments (closedBall (0:E) 1)
      isClosed_closedBall.measurableSet isBounded_closedBall
      (measure_closedBall_pos volume (0:E) zero_lt_one).ne').1
  have hfa : AEStronglyMeasurable f β := by
    have hfM : Measurable f := by unfold f; fun_prop
    exact hfM.aestronglyMeasurable
  have hf : Integrable f β := Integrable.of_bound hfa 1 (ae_of_all _ (fun y=>by
    rw [Real.norm_eq_abs]
    exact radialKernelSlope_abs_le_one (e-y) e he))
  have hF1 : Integrable (fun y:E=>‖e-y+s•e‖) β := by
    have H := VarianceCut.integrable_potential_slice β ((1+s)•e) hβ₁
    have heq : (fun y:E=>‖e-y+s•e‖)=(fun y:E=>‖(1+s)•e-y‖) := by
      funext y
      rw [add_smul,one_smul]
      congr 1
      abel
    rw [heq]
    exact H
  have hF0 : Integrable (fun y:E=>‖e-y‖) β := VarianceCut.integrable_potential_slice β e hβ₁
  have hF : Integrable F β := (hF1.sub hF0).sub (hf.const_mul s)
  have hInv := unitBall_inverse_distance_integrable_bound hd e
  have hg : Integrable g β := hInv.1.const_mul _
  have hnull : β {e}=0 := by
    have H := unitBallProb_real_closedBall_le_pow (E:=E) e (show (0:ℝ)≤0 by norm_num)
    rw [closedBall_zero,zero_pow (by omega : Module.finrank ℝ E≠0)] at H
    have H0 : β.real {e}=0 := le_antisymm H ENNReal.toReal_nonneg
    rw [←ENNReal.ofReal_toReal (measure_ne_top β {e})]
    simp [←measureReal_def,H0]
  have hAe : ∀ᵐ y ∂β,y≠e := by
    rw [ae_iff]
    simpa using hnull
  have hMajor : ∀ᵐ y:E ∂β, |F y|≤g y := by
    filter_upwards [hAe] with y hy
    have hp : 0<‖e-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
    have H := distanceKernelRemainder_fine (e-y) e he s hp
    unfold F g
    rw [abs_of_nonneg H.1]
    convert H.2 using 1
    ring
  have hI : |∫ y:E,F y ∂β|≤∫ y:E,g y ∂β :=
    (abs_integral_le_integral_abs).trans (integral_mono_ae hF.abs hg hMajor)
  have hIeq : (∫ y:E,F y ∂β)=
      VarianceCut.distancePotential β ((1+s)•e)-VarianceCut.distancePotential β e-
        s*(∫ y:E,f y ∂β) := by
    have hFEq : F = ((fun y:E=>‖e-y+s•e‖)-(fun y:E=>‖e-y‖))-(fun y:E=>s*f y) := rfl
    have hKernel : (fun y:E=>‖e-y+s•e‖)=(fun y:E=>‖(1+s)•e-y‖) := by
      funext y
      rw [add_smul,one_smul]
      congr 1
      abel
    rw [hFEq]
    calc
      _ = (∫ y:E,‖e-y+s•e‖-‖e-y‖ ∂β)-(∫ y:E,s*f y ∂β) := by
        exact integral_sub (hF1.sub hF0) (hf.const_mul s)
      _ = ((∫ y:E,‖e-y+s•e‖ ∂β)-(∫ y:E,‖e-y‖ ∂β))-s*(∫ y:E,f y ∂β) := by
        have H1 := integral_sub hF1 hF0
        have H2 : (∫ y:E,s*f y ∂β)=s*(∫ y:E,f y ∂β) := integral_const_mul s f
        exact congrArg₂ (· - ·) H1 H2
      _ = _ := by rw [hKernel]; rfl
  rw [hIeq] at hI
  have hG : (∫ y:E,g y ∂β)=(s^2/2)*(∫ y:E,‖e-y‖⁻¹ ∂β) := integral_const_mul _ _
  rw [hG] at hI
  exact hI.trans ((mul_le_mul_of_nonneg_left hInv.2 (by positivity)).trans_eq (by ring))

end ConvexDistancePolar
#print axioms ConvexDistancePolar.actual_ball_potential_quadratic_remainder
