/- SPDX-License-Identifier: MIT -/
import SharpVarianceCoefficientExact
import SymmetricSharpMomentLower
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OutwardTopGraph ConvexDistancePolar

/-- Uniform lower bound for the genuine variance at the sharp local exponent
A=(d+3)/2, for all centrally symmetric equal-volume centered convex sets. The coefficient is
the exact outward candidate D* times the explicit positive analytic
factor. No regularity, support, derivative, measurability, closedness,
or boundedness assumption is imposed on the original convex set. -/
theorem symmetric_convex_sharp_variance_lower_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ε:ℝ} (hε:0<ε) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    let Dstar :=
      2*(((volume : Measure (ℝ ∙ e₀)ᗮ).real (closedBall 0 1)/(volume : Measure E).real B) *
        (8*(Real.sqrt (2*(d+2)/d))^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3))))
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Set E, Convex ℝ K →
      (volume : Measure E) B=(volume : Measure E) K →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      originSymmetric K →
      hausdorffDist (closure K) B=h →
      k*Dstar-ε ≤
        (VarianceCut.pairDistanceVariance (normalizedVolume K)-
          VarianceCut.pairDistanceVariance β)/h^((d+3)/2) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  let D := 2*outwardSharpMomentCoefficient e₀
  let A := (d+3)/2
  have hβeq : normalizedVolume B=β := rfl
  obtain ⟨_,_,hk⟩ := actual_variance_conversion_factor_exact_positive hd e₀ he₀
  change 0<k at hk
  let γ := min (k/2) (ε/(4*(|D|+1)))
  let η := ε/(4*(k+1))
  have hγ : 0<γ := lt_min (by linarith) (div_pos hε (by positivity))
  have hη : 0<η := div_pos hε (by positivity)
  have hγk : γ≤k/2 := min_le_left _ _
  have hγD : γ≤ε/(4*(|D|+1)) := min_le_right _ _
  have hkγ : 0≤k-γ := by linarith
  have hγLoss : γ*D≤ε/4 := by
    have hγMul := (le_div_iff₀ (by positivity : 0<4*(|D|+1))).mp hγD
    have hγAbs := mul_le_mul_of_nonneg_left (le_abs_self D) hγ.le
    nlinarith only [hγMul,hγAbs,hγ.le]
  have hηLoss : k*η≤ε/4 := by
    have hh : η*(4*(k+1))=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hη.le]
  have hLoss : k*D-ε≤(k-γ)*(D-η) := by
    have hp := mul_nonneg hγ.le hη.le
    nlinarith only [hγLoss,hηLoss,hp,hε]
  have hMom := symmetric_convex_sharp_moment_lower_uniform e₀ he₀ hd hη
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_explicitLeadingFactor hd e₀ he₀ hγ
  have hhPos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
  have hhSmall : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  change ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Set E, Convex ℝ K →
    (volume : Measure E) B=(volume : Measure E) K →
    (∫ x : E, x ∂normalizedVolume K)=0 →
    originSymmetric K →
    hausdorffDist (closure K) B=h →
    k*D-ε≤(VarianceCut.pairDistanceVariance (normalizedVolume K)-
      VarianceCut.pairDistanceVariance β)/h^A
  filter_upwards [hMom,hhPos,hhSmall] with h hM hh hsmall
  intro K hcv hV hc hsym hH
  let L := closure K
  let G := (∫ x : E, ‖x‖^2 ∂normalizedVolume K)-(∫ x : E, ‖x‖^2 ∂β)
  have hh' : 0<h := hh
  have hp : 0<h^A := Real.rpow_pos_of_pos hh' _
  have hMom' := hM K hcv hV hsym hH
  change D-η≤G/h^A at hMom'
  obtain ⟨hmap,hvol⟩ := normalizedVolume_convex_closure K hcv
  have hMap : normalizedVolume L=normalizedVolume K := hmap
  have hVL : (volume : Measure E) L=(volume : Measure E) B := hvol.trans hV.symm
  have hVL₀ : (volume : Measure E) L≠0 :=
    hVL.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVLfin : (volume : Measure E) L≠∞ :=
    hVL.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet
    hcv.closure hVL₀ hVLfin
  have hcL : (∫ x : E, x ∂normalizedVolume L)=0 := by rw [hMap,hc]
  have hHL : hausdorffDist L B<δ := hH ▸ hsmall
  have hhLocal := hLocal L isClosed_closure hcv.closure hbL hVL hcL hHL
  rw [hMap] at hhLocal
  change 0≤G ∧ VarianceCut.pairDistanceVariance (normalizedVolume K)-
    VarianceCut.pairDistanceVariance β≥(k-γ)*G at hhLocal
  calc
    _ ≤ (k-γ)*(D-η) := hLoss
    _ ≤ (k-γ)*(G/h^A) := mul_le_mul_of_nonneg_left hMom' hkγ
    _ = ((k-γ)*G)/h^A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hhLocal.2 hp.le

#print axioms symmetric_convex_sharp_variance_lower_uniform
end SharpMomentGeometry
