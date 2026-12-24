/- SPDX-License-Identifier: MIT -/
import SharpAffineUnitNormalization
import SharpAllConvexVarianceLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp local lower bound in arbitrary volume, at the body's true
centroid and equal-volume ball, expressed in scale-invariant units. -/
theorem all_scale_convex_sharp_variance_lower_uniform
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {ε:ℝ} (hε:0<ε) :
    let d : ℝ := Module.finrank ℝ E
    let M := VarianceCut.innerSpaceMean (unitBallProb : Measure E) unitBallProb
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      ∀ r:ℝ, 0<r →
      let a := ∫ x:E,x ∂normalizedVolume K
      let B := closedBall a r
      (volume:Measure E) B=(volume:Measure E) K →
      hausdorffDist (closure K) B/r=h →
      k*outwardSharpMomentCoefficient e-ε ≤
        ((VarianceCut.pairDistanceVariance (normalizedVolume K)-
          VarianceCut.pairDistanceVariance (normalizedVolume B))/r^2)/h^((d+3)/2) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let M := VarianceCut.innerSpaceMean (unitBallProb : Measure E) unitBallProb
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  let C := closedBall (0:E) 1
  have H := all_convex_sharp_variance_lower_uniform e he hd hε
  change ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ L:Set E, Convex ℝ L →
    (volume:Measure E) C=(volume:Measure E) L →
    (∫ x:E,x ∂normalizedVolume L)=0 →
    hausdorffDist (closure L) C=h →
    k*outwardSharpMomentCoefficient e-ε≤
      (VarianceCut.pairDistanceVariance (normalizedVolume L)-
        VarianceCut.pairDistanceVariance (unitBallProb : Measure E))/h^((d+3)/2) at H
  filter_upwards [H] with h hh
  intro K hcv r hr hV hH
  obtain ⟨L,hLc,hLcv,hLV,hcc,hHL,hVar⟩ := actual_affine_unit_normalization K hcv hr hV
  rw [hH] at hHL
  have hh' := hh L hLcv hLV hcc (by rw [hLc.closure_eq,hHL])
  change k*outwardSharpMomentCoefficient e-ε ≤
    ((ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
      ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall (∫ x:E,x ∂normalizedVolume K) r)))/r^2)/h^((d+3)/2)
  rw [hVar,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  exact hh'
end SharpMomentGeometry
#print axioms SharpMomentGeometry.all_scale_convex_sharp_variance_lower_uniform
