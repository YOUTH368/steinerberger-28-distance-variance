/- SPDX-License-Identifier: MIT -/
import NegativeAnnulusSymmDiffLimit
import NegativeProjectedExactSandwichActual
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The entire real projected strict missing-ray level set converges
to its calibrated annulus in normalized Haar symmetric-difference measure
in each moving transverse space. This is more than Hausdorff convergence. -/
theorem asymptotic_optimal_projected_negative_symmDiff_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real
        (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ ∆
          radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ)) /
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  dsimp only
  apply normalized_annular_symmDiff_tendsto_of_rescaled_sandwich hd
    (fun i=>unitHausdorff (K i)) hH e he
    (fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ) hτ hτD
  intro η hη hτlo hτhi
  exact asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hη hτlo hτhi

/-- The normalized symmetric-difference conclusion for each chosen
oriented hemisphere of the origin-symmetric sharp class. -/
theorem symmetric_asymptotic_optimal_projected_negative_symmDiff_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>(volume:Measure (ℝ∙e i)ᗮ).real
        (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ ∆
          radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ)) /
        (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l (𝓝 0) := by
  dsimp only
  apply normalized_annular_symmDiff_tendsto_of_rescaled_sandwich hd
    (fun i=>unitHausdorff (K i)) hH e he
    (fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ) hτ hτD
  intro η hη hτlo hτhi
  exact symmetric_asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hη hτlo hτhi

#print axioms asymptotic_optimal_projected_negative_symmDiff_limit
#print axioms symmetric_asymptotic_optimal_projected_negative_symmDiff_limit
end SharpMomentGeometry
