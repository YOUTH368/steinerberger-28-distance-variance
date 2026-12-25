/- SPDX-License-Identifier: MIT -/
import LinearVarianceConversionCutoff
import VarianceCutoffQuadratic
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Dimension-independent explicit linear lower bound for the
Hausdorff cutoff, valid for every 0<γ≤1 and every unit direction. -/
theorem linearVarianceConversionCutoff_ge_linear (e:E) (he:‖e‖=1)
    {γ:ℝ} (hγ:0<γ) (hγ1:γ≤1) :
    γ/108≤linearVarianceConversionCutoff e γ := by
  let β := (unitBallProb:Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let ε := min 1 (γ/(8*(M+1)))
  have hM0 : 0≤M := integral_nonneg fun _=>norm_nonneg _
  have hM2 : M≤2 := unitBall_innerSpaceMean_le_two
  have hl0 : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hl1 : l≤1 := (abs_le.mp (actual_unitBall_radial_derivative_abs_le_one e he)).2
  have hεeq : ε=γ/(8*(M+1)) := by
    apply min_eq_right
    apply (div_le_one (by positivity)).2
    linarith only [hγ1,hM0]
  have hεlow : γ/24≤ε := by
    rw [hεeq]
    apply div_le_div_of_nonneg_left hγ.le (by positivity)
    linarith only [hM2]
  change γ/108≤min (ε/3) (min 1 (γ/(12*(l+2)^2)))
  apply le_min
  · linarith only [hεlow,hγ.le]
  · apply le_min
    · linarith only [hγ1]
    · have hlsq := (sq_le_sq₀ (by linarith : 0≤l+2) (by norm_num : 0≤(3:ℝ))).2 (by linarith only [hl1])
      exact div_le_div_of_nonneg_left hγ.le (by positivity) (by nlinarith only [hlsq])


end ConvexDistancePolar
#print axioms ConvexDistancePolar.linearVarianceConversionCutoff_ge_linear
