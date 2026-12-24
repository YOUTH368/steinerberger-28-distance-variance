/- SPDX-License-Identifier: MIT -/
import SymmetricCalibratedRawWitness
import SymmetricRawVarianceTransfer
import SymmetricSharpVarianceLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open OutwardTopGraph ConvexDistancePolar

/-- The sharp local variance coefficient is exactly the uniform all-convex
lower bound: a family of actual centered equal-volume convex bodies
attains it asymptotically at their own Hausdorff distance, with prescribed
raw height asymptotically preserved. No auxiliary analytic assumption. -/
theorem symmetric_sharp_variance_optimal_local_coefficient
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    let Dstar :=
      2*(((volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1)/(volume : Measure E).real B) *
        (8*(Real.sqrt (2*(d+2)/d))^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3))))
    (∀ ε:ℝ, 0<ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Set E, Convex ℝ K →
      (volume : Measure E) B=(volume : Measure E) K →
      (∫ x:E,x ∂normalizedVolume K)=0 →
      originSymmetric K →
      hausdorffDist (closure K) B=h →
      k*Dstar-ε≤(VarianceCut.pairDistanceVariance (normalizedVolume K)-
        VarianceCut.pairDistanceVariance β)/h^((d+3)/2)) ∧
    (∃ L : ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume : Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B ∧ (∀ x∈L h,-x∈L h)) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>(VarianceCut.pairDistanceVariance (normalizedVolume (L h))-
        VarianceCut.pairDistanceVariance β)/(hausdorffDist (L h) B)^((d+3)/2))
        (𝓝[>] 0) (𝓝 (k*Dstar))) := by
  dsimp only
  constructor
  · intro ε hε
    exact symmetric_convex_sharp_variance_lower_uniform e he hd hε
  · obtain ⟨K,C,hC,hRaw,hLim⟩ := calibrated_ambient_symmetric_raw_witness e he hd
    have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
    have hA : 2<((Module.finrank ℝ E:ℝ)+3)/2 := by linarith
    apply actual_symmetric_raw_witness_variance_transfer hd e he K hA hC
    · exact hRaw.mono fun _ hh=>⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2⟩
    · exact hRaw.mono fun _ hh=>hh.2.2.2.1
    · exact hLim
end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_sharp_variance_optimal_local_coefficient
