/- SPDX-License-Identifier: MIT -/
import UnitBallQuadraticPotential
import ExplicitBallSquaredLinearization
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Linear-height radius cutoff for actual squared-radius linearization. -/
def linearRadialLinearizationCutoff (ε:ℝ) : ℝ := ε/3

theorem linearRadialLinearizationCutoff_pos {ε:ℝ} (hε:0<ε) :
    0<linearRadialLinearizationCutoff ε := by unfold linearRadialLinearizationCutoff; positivity

/-- Quantitative squared-radius expansion on the whole actual annulus,
with the explicit cutoff. Eliminates the formerly existential derivative
neighborhood. -/
theorem actual_unitBall_radial_linearization_linear_cutoff
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    {ε:ℝ} (hε:0<ε) (x:E)
    (hx:|‖x‖-1|≤linearRadialLinearizationCutoff ε) :
    let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E)
    |VarianceCut.distancePotential (unitBallProb:Measure E) x-
      VarianceCut.distancePotential (unitBallProb:Measure E) e-
      (l/2)*(‖x‖^2-1)|≤ε* |‖x‖^2-1| := by
  dsimp only
  let β := (unitBallProb:Measure E)
  let P := VarianceCut.distancePotential β
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let s := ‖x‖-1
  have hs : |s|≤ε/3 := hx
  have hNorm : ‖x‖=‖‖x‖•e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),he,mul_one]
  have hrad : P x=P (‖x‖•e) :=
    VarianceCut.potential_eq_of_norm_eq β (fun L=>unitBallProb_map_isometry L) hNorm
  have hTaylor := actual_ball_potential_quadratic_remainder hd e he s
  change |P ((1+s)•e)-P e-s*l|≤(5/2)*s^2 at hTaylor
  have hsEq : 1+s=‖x‖ := by unfold s; ring
  rw [hsEq,←hrad] at hTaylor
  have hl : |l|≤1 := actual_unitBall_radial_derivative_abs_le_one e he
  have hCorr : |s*l-(l/2)*(‖x‖^2-1)|≤(1/2)*s^2 := by
    have hEq : s*l-(l/2)*(‖x‖^2-1)= -(l/2)*s^2 := by unfold s; ring
    rw [hEq,abs_mul,abs_neg,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_pow]
    calc
      _ ≤ (1/2)* |s| ^2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num)) (sq_nonneg _)
      _ = _ := by rw [sq_abs]
  have hS : |s|≤|‖x‖^2-1| := by
    have hEq : ‖x‖^2-1=s*(‖x‖+1) := by unfold s; ring
    rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖+1)]
    nlinarith only [mul_nonneg (norm_nonneg x) (abs_nonneg s)]
  change |P x-P e-(l/2)*(‖x‖^2-1)|≤_
  calc
    _ = |(P x-P e-s*l)+(s*l-(l/2)*(‖x‖^2-1))| := by congr 1; ring
    _ ≤ |P x-P e-s*l|+|s*l-(l/2)*(‖x‖^2-1)| := abs_add_le _ _
    _ ≤ 3*s^2 := by linarith only [hTaylor,hCorr]
    _ ≤ ε* |s| := by rw [←sq_abs]; nlinarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg s)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hε.le


end ConvexDistancePolar
#print axioms ConvexDistancePolar.linearRadialLinearizationCutoff_pos
#print axioms ConvexDistancePolar.actual_unitBall_radial_linearization_linear_cutoff
