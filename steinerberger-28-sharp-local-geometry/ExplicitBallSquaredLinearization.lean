/- SPDX-License-Identifier: MIT -/
import ExplicitBallPotentialRemainder
import SharpVarianceLocalNative
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit positive radius cutoff for squared-radius linearization
of the true unit-ball potential at the boundary. -/
def explicitRadialLinearizationCutoff (ε:ℝ) : ℝ :=
  min (ε*(min 1 (ε/8))/2) ε

theorem explicitRadialLinearizationCutoff_pos {ε:ℝ} (hε:0<ε) :
    0<explicitRadialLinearizationCutoff ε := by
  unfold explicitRadialLinearizationCutoff
  exact lt_min (div_pos (mul_pos hε (lt_min zero_lt_one (by positivity))) (by norm_num)) hε

theorem actual_unitBall_radial_derivative_abs_le_one (e:E) (he:‖e‖=1) :
    |∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E)|≤1 := by
  let β := (unitBallProb:Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let f := fun y:E=>⟪e-y,e⟫/‖e-y‖
  have hfM : AEStronglyMeasurable f β := by
    have hm : Measurable f := by unfold f; fun_prop
    exact hm.aestronglyMeasurable
  have hf : Integrable f β := Integrable.of_bound hfM 1 (ae_of_all _ (fun y=>by
    rw [Real.norm_eq_abs]
    exact radialKernelSlope_abs_le_one (e-y) e he))
  apply (abs_integral_le_integral_abs).trans
  have H := integral_mono hf.abs (integrable_const (1:ℝ)) (fun y=>radialKernelSlope_abs_le_one (e-y) e he)
  simpa using H

/-- Quantitative squared-radius expansion on the whole actual annulus,
with the explicit cutoff. Eliminates the formerly existential derivative
neighborhood. -/
theorem actual_unitBall_radial_linearization_explicit
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    {ε:ℝ} (hε:0<ε) (x:E)
    (hx:|‖x‖-1|≤explicitRadialLinearizationCutoff ε) :
    let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E)
    |VarianceCut.distancePotential (unitBallProb:Measure E) x-
      VarianceCut.distancePotential (unitBallProb:Measure E) e-
      (l/2)*(‖x‖^2-1)|≤ε* |‖x‖^2-1| := by
  dsimp only
  let β := (unitBallProb:Measure E)
  let P := VarianceCut.distancePotential β
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let s := ‖x‖-1
  let q := min 1 (ε/8)
  have hq : 0<q := lt_min zero_lt_one (by positivity)
  have hq1 : q≤1 := min_le_left _ _
  have hqε : q≤ε/8 := min_le_right _ _
  have hs : |s|≤ε*q/2 := hx.trans (min_le_left _ _)
  have hsε : |s|≤ε := hx.trans (min_le_right _ _)
  have hNorm : ‖x‖=‖‖x‖•e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),he,mul_one]
  have hrad : P x=P (‖x‖•e) :=
    VarianceCut.potential_eq_of_norm_eq β (fun L=>unitBallProb_map_isometry L) hNorm
  have hTaylor := actual_ball_potential_explicit_remainder (by omega : 0<Module.finrank ℝ E) e he s q hq hq1
  change |P ((1+s)•e)-P e-s*l|≤2* |s| *q+s^2/(2*q) at hTaylor
  have hsEq : 1+s=‖x‖ := by unfold s; ring
  rw [hsEq,←hrad] at hTaylor
  have hqerr : 2* |s| *q≤(ε/4)* |s| := by
    nlinarith only [mul_le_mul_of_nonneg_left hqε (abs_nonneg s)]
  have hsErr : s^2/(2*q)≤(ε/4)* |s| := by
    apply (div_le_iff₀ (by positivity : 0<2*q)).2
    have H := mul_le_mul_of_nonneg_left hs (abs_nonneg s)
    rw [←sq_abs] 
    nlinarith only [H]
  have hLin : |P x-P e-s*l|≤(ε/2)* |s| := by linarith only [hTaylor,hqerr,hsErr]
  have hl : |l|≤1 := actual_unitBall_radial_derivative_abs_le_one e he
  have hCorr : |s*l-(l/2)*(‖x‖^2-1)|≤(ε/2)* |s| := by
    have hEq : s*l-(l/2)*(‖x‖^2-1)= -(l/2)*s^2 := by unfold s; ring
    rw [hEq,abs_mul,abs_neg,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_pow]
    calc
      _ ≤ (1/2)* |s| ^2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num)) (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsε (abs_nonneg s)]
  have hS : |s|≤|‖x‖^2-1| := by
    have hEq : ‖x‖^2-1=s*(‖x‖+1) := by unfold s; ring
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖+1)]
    nlinarith only [mul_nonneg (norm_nonneg x) (abs_nonneg s)]
  change |P x-P e-(l/2)*(‖x‖^2-1)|≤_
  calc
    _ = |(P x-P e-s*l)+(s*l-(l/2)*(‖x‖^2-1))| := by congr 1; ring
    _ ≤ |P x-P e-s*l|+|s*l-(l/2)*(‖x‖^2-1)| := abs_add_le _ _
    _ ≤ ε* |s| := by linarith only [hLin,hCorr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hε.le

end ConvexDistancePolar
#print axioms ConvexDistancePolar.explicitRadialLinearizationCutoff_pos
#print axioms ConvexDistancePolar.actual_unitBall_radial_derivative_abs_le_one
#print axioms ConvexDistancePolar.actual_unitBall_radial_linearization_explicit
