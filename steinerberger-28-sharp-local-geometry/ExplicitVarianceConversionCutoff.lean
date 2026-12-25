/- SPDX-License-Identifier: MIT -/
import ExplicitVarianceRadialGap
import SharpVarianceCoefficientExact
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Completely explicit Hausdorff cutoff in the leading variance
comparison. It involves only unit-ball constants and the requested loss γ. -/
def explicitVarianceConversionCutoff (e:E) (γ:ℝ) : ℝ :=
  let β := (unitBallProb:Measure E)
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let M := VarianceCut.innerSpaceMean β β
  let ε := min 1 (γ/(8*(M+1)))
  min (explicitRadialLinearizationCutoff ε) (min 1 (γ/(12*(l+2)^2)))

theorem explicitVarianceConversionCutoff_pos (e:E) (he:‖e‖=1) {γ:ℝ} (hγ:0<γ) :
    0<explicitVarianceConversionCutoff e γ := by
  let β := (unitBallProb:Measure E)
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let M := VarianceCut.innerSpaceMean β β
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hM : 0≤M := integral_nonneg fun _=>norm_nonneg _
  let ε := min 1 (γ/(8*(M+1)))
  have hε : 0<ε := lt_min zero_lt_one (div_pos hγ (by positivity))
  change 0<min (explicitRadialLinearizationCutoff ε) (min 1 (γ/(12*(l+2)^2)))
  exact lt_min (explicitRadialLinearizationCutoff_pos hε)
    (lt_min zero_lt_one (div_pos hγ (by positivity)))

/-- Explicit-cutoff version of the actual variance-to-radial-moment
comparison with the exact dimension-dependent leading factor. -/
theorem actual_convex_variance_local_explicitLeadingFactor_with_cutoff
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    {γ:ℝ} (hγ:0<γ) (K:Set E) (hK:IsClosed K) (hcv:Convex ℝ K)
    (hb:Bornology.IsBounded K)
    (hV:(volume:Measure E) K=(volume:Measure E) (closedBall (0:E) 1))
    (hc:(∫ x:E,x ∂normalizedVolume K)=0)
    (hH:hausdorffDist K (closedBall (0:E) 1)<explicitVarianceConversionCutoff e γ) :
    let d:ℝ := Module.finrank ℝ E
    let β := (unitBallProb:Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    let α := normalizedVolume K
    let G := (∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
    0≤G ∧ (k-γ)*G≤VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let β := (unitBallProb:Measure E)
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
  let Mβ := VarianceCut.innerSpaceMean β β
  let k := 2*(1-(d+1)*(2*d+1)*Mβ^2/(4*d^2))
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hMβ : 0≤Mβ := integral_nonneg fun _=>norm_nonneg _
  let ε := min 1 (γ/(8*(Mβ+1)))
  have hε : 0<ε := lt_min zero_lt_one (div_pos hγ (by positivity))
  have hε₁ : ε≤1 := min_le_left _ _
  have hε₂ : ε≤γ/(8*(Mβ+1)) := min_le_right _ _
  have hεLoss : 4*Mβ*ε≤γ/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<8*(Mβ+1))).mp hε₂
    nlinarith [hε.le]
  let δ := explicitVarianceConversionCutoff e γ
  have hδ : 0<δ := explicitVarianceConversionCutoff_pos e he hγ
  have hδ₁ : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ≤γ/(12*(l+2)^2) := (min_le_right _ _).trans (min_le_right _ _)
  have hδLin : δ≤explicitRadialLinearizationCutoff ε := min_le_left _ _
  have hne : K.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty,measure_empty] at hV
    exact (measure_closedBall_pos (volume:Measure E) 0 (by norm_num : (0:ℝ)<1)).ne' hV.symm
  obtain ⟨hOut,hIn⟩ := convex_hausdorff_symmetricDifference_annulus K hK hcv hb hne hH
  obtain ⟨hG,_,hGap⟩ := actual_variance_local_radial_gap_explicit hd e he hε K hK.measurableSet hb hV hc
    (fun x hx=>(hOut x hx).trans_le hδLin) (fun x hx=>(hIn x hx).trans_le hδLin)
  let α := normalizedVolume K
  let G := (∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
  change 0≤G at hG
  change VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β ≥
    (2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G)*G at hGap
  have hGup : G≤6*δ := actual_moment_defect_le_of_annulus K hK.measurableSet hb hV hδ.le hδ₁ hOut hIn
  have hLs : (l+2*ε)^2≤(l+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hLoss₂ : (l+2*ε)^2*G≤γ/2 := by
    have htmp := (le_div_iff₀ (by positivity : 0<12*(l+2)^2)).mp hδ₂
    calc
      _ ≤ (l+2)^2*(6*δ) := mul_le_mul hLs hGup hG (sq_nonneg _)
      _ ≤ _ := by linarith only [htmp]
  obtain ⟨hk,_,_⟩ := actual_variance_conversion_factor_exact_positive hd e he
  change 2-2*Mβ*l=k at hk
  have hCoeff : k-γ≤2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G := by
    rw [←hk]
    nlinarith only [hεLoss,hLoss₂]
  exact ⟨hG,(mul_le_mul_of_nonneg_right hCoeff hG).trans hGap⟩

end ConvexDistancePolar
#print axioms ConvexDistancePolar.explicitVarianceConversionCutoff_pos
#print axioms ConvexDistancePolar.actual_convex_variance_local_explicitLeadingFactor_with_cutoff
