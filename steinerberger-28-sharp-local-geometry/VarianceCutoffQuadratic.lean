/- SPDX-License-Identifier: MIT -/
import ExplicitVarianceConversionCutoff
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unit-ball mean pair distance is at most the diameter two. -/
theorem unitBall_innerSpaceMean_le_two :
    VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb≤2 := by
  let β := (unitBallProb:Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let B := closedBall (0:E) 1
  have hβ : ∀ᵐ y ∂β,y∈B := normalizedVolume_ae_mem B isClosed_closedBall.measurableSet
  have hBoth : ∀ᵐ p:E×E ∂β.prod β, p.1∈B ∧ p.2∈B := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet :
      MeasurableSet (B×ˢB))).2
    filter_upwards [hβ] with x hx
    filter_upwards [hβ] with y hy
    exact ⟨hx,hy⟩
  have hBound : ∀ᵐ p:E×E ∂β.prod β,‖p.1-p.2‖≤(2:ℝ) := by
    filter_upwards [hBoth] with p hp
    have h1 : ‖p.1‖≤1 := by simpa [B,mem_closedBall,dist_zero_right] using hp.1
    have h2 : ‖p.2‖≤1 := by simpa [B,mem_closedBall,dist_zero_right] using hp.2
    exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
  unfold VarianceCut.innerSpaceMean
  have hI := integral_mono_of_nonneg (ae_of_all _ (fun p:E×E=>norm_nonneg (p.1-p.2)))
    (integrable_const (2:ℝ)) hBound
  simpa [β] using hI

/-- Dimension-independent explicit quadratic lower bound for the
Hausdorff cutoff, valid for every 0<γ≤1 and every unit direction. -/
theorem explicitVarianceConversionCutoff_ge_quadratic (e:E) (he:‖e‖=1)
    {γ:ℝ} (hγ:0<γ) (hγ1:γ≤1) :
    γ^2/9216≤explicitVarianceConversionCutoff e γ := by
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
  have hεpos : 0<ε := by rw [hεeq]; positivity
  have hε1 : ε≤1 := min_le_left _ _
  have hεlow : γ/24≤ε := by
    rw [hεeq]
    apply div_le_div_of_nonneg_left hγ.le (by positivity)
    linarith only [hM2]
  have hεq : min 1 (ε/8)=ε/8 := min_eq_right (by linarith)
  have hδlin : explicitRadialLinearizationCutoff ε=ε^2/16 := by
    unfold explicitRadialLinearizationCutoff
    rw [hεq,min_eq_left]
    · ring
    · nlinarith only [mul_le_mul_of_nonneg_right hε1 hεpos.le,hεpos]
  change γ^2/9216≤min (explicitRadialLinearizationCutoff ε) (min 1 (γ/(12*(l+2)^2)))
  rw [hδlin]
  apply le_min
  · have hsq := (sq_le_sq₀ (by positivity : 0≤γ/24) hεpos.le).2 hεlow
    nlinarith only [hsq]
  · apply le_min
    · have hsq := (sq_le_sq₀ hγ.le zero_le_one).2 hγ1
      nlinarith only [hsq]
    · have hγsq := mul_le_mul_of_nonneg_right hγ1 hγ.le
      have hlsq := (sq_le_sq₀ (by linarith : 0≤l+2) (by norm_num : 0≤(3:ℝ))).2 (by linarith only [hl1])
      calc
        γ^2/9216≤γ/108 := by nlinarith only [hγsq,hγ.le]
        _≤_ := div_le_div_of_nonneg_left hγ.le (by positivity) (by nlinarith only [hlsq])

end ConvexDistancePolar
#print axioms ConvexDistancePolar.unitBall_innerSpaceMean_le_two
#print axioms ConvexDistancePolar.explicitVarianceConversionCutoff_ge_quadratic
