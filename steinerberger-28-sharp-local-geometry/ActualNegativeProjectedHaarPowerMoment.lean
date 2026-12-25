/- SPDX-License-Identifier: MIT -/
import TransverseAnnularMomentSqueeze
import NegativeProjectedExactSandwichActual
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact leading normalized transverse Haar radial power moment of the actual
projected inward-deficiency directions, along unrestricted
asymptotically sharp convex families. Direct set inclusions are used,
not just Hausdorff convergence. -/
theorem asymptotic_optimal_projected_negative_haar_power_moment_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (k:ℕ) {τ:ℝ} (hτ:0<τ)
    (hτhi:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let m := Module.finrank ℝ E-1
    Tendsto (fun i=>(∫ x:(ℝ∙e i)ᗮ in
      projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,‖x‖^k) /
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l
      (𝓝 (((m:ℝ)/((m:ℝ)+k))*(calibratedNegativeOuterRadius T τ^(m+k)-calibratedNegativeInnerRadius T τ^(m+k)))) := by
  dsimp only
  refine transverse_haar_power_moment_tendsto_of_rescaled_negative_annular_sandwich e he hd
    (fun i=>unitHausdorff (K i)) hH
    (fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ) k
    hτ hτhi ?_
  intro η hη hτlo hτhi'
  exact asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd
    K hAdm hPos hH hRatio e he hApex hτ hη hτlo hτhi'

/-- Exact leading normalized transverse Haar radial power moment of the genuine oriented
negative radial levels in the centrally symmetric antipodal sharp class. -/
theorem symmetric_asymptotic_optimal_projected_negative_haar_power_moment_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (k:ℕ) {τ:ℝ} (hτ:0<τ)
    (hτhi:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let m := Module.finrank ℝ E-1
    Tendsto (fun i=>(∫ x:(ℝ∙e i)ᗮ in
      projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,‖x‖^k) /
      (volume:Measure (ℝ∙e i)ᗮ).real (closedBall 0 1)) l
      (𝓝 (((m:ℝ)/((m:ℝ)+k))*(calibratedNegativeOuterRadius T τ^(m+k)-calibratedNegativeInnerRadius T τ^(m+k)))) := by
  dsimp only
  refine transverse_haar_power_moment_tendsto_of_rescaled_negative_annular_sandwich e he hd
    (fun i=>unitHausdorff (K i)) hH
    (fun i=>projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ) k
    hτ hτhi ?_
  intro η hη hτlo hτhi'
  exact symmetric_asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd
    K hAdm hSym hPos hH hRatio e he hApex hτ hη hτlo hτhi'

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_projected_negative_haar_power_moment_limit
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_projected_negative_haar_power_moment_limit
