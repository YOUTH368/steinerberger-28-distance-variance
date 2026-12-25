/- SPDX-License-Identifier: MIT -/
import ExplicitDistanceKernelRemainder
import SharpBallPotentialDerivative
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform volume of a small ambient ball under unit-ball probability
is at most q, in positive dimension and for q≤1. -/
theorem unitBallProb_real_closedBall_le_radius
    (hd:0<Module.finrank ℝ E) (e:E) {q:ℝ} (hq:0≤q) (hq1:q≤1) :
    (unitBallProb:Measure E).real (closedBall e q)≤q := by
  let B := closedBall (0:E) 1
  let V := (volume:Measure E).real B
  have hVpos : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hEq : (unitBallProb:Measure E).real (closedBall e q)=
      (volume:Measure E).real (closedBall e q∩B)/V := by
    unfold Measure.real unitBallProb V B
    rw [Measure.smul_apply,Measure.restrict_apply measurableSet_closedBall,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv]
    simp only [measureReal_def,div_eq_mul_inv]
    ring
  rw [hEq]
  have hsub : closedBall e q∩B⊆closedBall e q := inter_subset_left
  have hM := measureReal_mono (μ:=volume) hsub measure_closedBall_lt_top.ne
  have hC : (volume:Measure E).real (closedBall e q)=q^Module.finrank ℝ E*V :=
    Measure.addHaar_real_closedBall' volume e hq
  have hPow : q^Module.finrank ℝ E≤q := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hn,pow_succ]
    have H : q^n≤1 := pow_le_one₀ hq hq1
    simpa using mul_le_mul_of_nonneg_right H hq
  rw [hC] at hM
  exact (div_le_iff₀ hVpos).2 (hM.trans (mul_le_mul_of_nonneg_right hPow hVpos.le))

/-- Explicit integrated norm-kernel remainder, obtained by splitting a
small ball around the one singular point. For any q in (0,1],
the potential error is at most 2|s|q+s²/(2q). -/
theorem actual_ball_potential_explicit_remainder
    (hd:0<Module.finrank ℝ E) (e:E) (he:‖e‖=1) (s q:ℝ)
    (hq:0<q) (hq1:q≤1) :
    |VarianceCut.distancePotential (unitBallProb:Measure E) ((1+s)•e)-
      VarianceCut.distancePotential (unitBallProb:Measure E) e-
      s*(∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E))|
      ≤2* |s| *q+s^2/(2*q) := by
  let β := (unitBallProb:Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let F := fun y:E=>distanceKernelRemainder (e-y) e s
  let f := fun y:E=>⟪e-y,e⟫/‖e-y‖
  let S := closedBall e q
  let g := fun y:E=>S.indicator (fun _=>2* |s|) y+s^2/(2*q)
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
  have hg : Integrable g β :=
    ((integrable_const _).indicator measurableSet_closedBall).add (integrable_const _)
  have hMajor : ∀ y:E,|F y|≤g y := by
    intro y
    by_cases hy:y∈S
    · unfold g
      rw [indicator_of_mem hy]
      exact (distanceKernelRemainder_coarse (e-y) e he s).trans (le_add_of_nonneg_right (by positivity))
    · unfold g
      rw [indicator_of_notMem hy,zero_add]
      have hqv : q≤‖e-y‖ := by
        change y∉closedBall e q at hy
        rw [mem_closedBall,dist_eq_norm,norm_sub_rev,not_le] at hy
        exact hy.le
      exact distanceKernelRemainder_far_abs (e-y) e he s q hq hqv
  have hI : |∫ y:E,F y ∂β|≤∫ y:E,g y ∂β :=
    (abs_integral_le_integral_abs).trans (integral_mono hF.abs hg hMajor)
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
  have hG : (∫ y:E,g y ∂β)=2* |s| *β.real S+s^2/(2*q) := by
    unfold g
    rw [integral_add ((integrable_const _).indicator measurableSet_closedBall) (integrable_const _),
      integral_indicator measurableSet_closedBall,setIntegral_const,integral_const]
    simp [S,measureReal_def,smul_eq_mul,mul_comm]
  rw [hIeq,hG] at hI
  have hMass : β.real S≤q := unitBallProb_real_closedBall_le_radius hd e hq.le hq1
  exact hI.trans (add_le_add (mul_le_mul_of_nonneg_left hMass (show 0≤(2:ℝ)* |s| by positivity)) le_rfl)

end ConvexDistancePolar
#print axioms ConvexDistancePolar.unitBallProb_real_closedBall_le_radius
#print axioms ConvexDistancePolar.actual_ball_potential_explicit_remainder
