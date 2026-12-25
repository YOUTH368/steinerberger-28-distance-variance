/- SPDX-License-Identifier: MIT -/
import CanonicalSphereMissingFraction
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Canonical Haar-induced sphere probability of actual missing
directions, with the sharp transverse scale removed. -/
def scaledCanonicalSphereMissingFraction (C:Set E) (h τ:ℝ) : ℝ :=
  (((volume:Measure E).toSphere).real (missingSphereDirections C h τ)/
    ((volume:Measure E).toSphere).real univ) /
      (Real.sqrt h)^(Module.finrank ℝ E-1)

theorem scaledCanonicalSphereMissingFraction_eq (C:Set E) (hC:IsClosed C)
    (hd:2≤Module.finrank ℝ E) (h τ:ℝ) :
    scaledCanonicalSphereMissingFraction C h τ = scaledTotalSolidAngleFraction C h τ := by
  unfold scaledCanonicalSphereMissingFraction scaledTotalSolidAngleFraction
  rw [canonicalSphereMissingFraction_eq_volumeFraction C hC hd h τ]

/-- Exact asymptotics of the canonical sphere probability of missing
directions. The sphere measure is Mathlib's Haar-induced toSphere measure. -/
theorem asymptotic_optimal_canonical_sphere_fraction_limit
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
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>scaledCanonicalSphereMissingFraction (closure (K i)) (unitHausdorff (K i)) τ) l
      (𝓝 (((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ))*solidAngleUnitVolumeRatio e₀)) := by
  dsimp only
  apply (asymptotic_optimal_total_solid_angle_fraction_limit
    e₀ he₀ hd K hAdm hPos hH hRatio e he hApex hτ hτD).congr'
  exact Filter.Eventually.of_forall (fun i=>(scaledCanonicalSphereMissingFraction_eq
    (closure (K i)) isClosed_closure hd (unitHausdorff (K i)) τ).symm)

/-- Same canonical sphere probability limit, with the exact factor two
for both antipodal tips of the symmetric sharp class. -/
theorem symmetric_asymptotic_optimal_canonical_sphere_fraction_limit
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
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>scaledCanonicalSphereMissingFraction (closure (K i)) (unitHausdorff (K i)) τ) l
      (𝓝 ((2*((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ)))*solidAngleUnitVolumeRatio e₀)) := by
  dsimp only
  apply (symmetric_asymptotic_optimal_total_solid_angle_fraction_limit
    e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex hτ hτD).congr'
  exact Filter.Eventually.of_forall (fun i=>(scaledCanonicalSphereMissingFraction_eq
    (closure (K i)) isClosed_closure hd (unitHausdorff (K i)) τ).symm)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.scaledCanonicalSphereMissingFraction_eq
#print axioms SharpMomentGeometry.asymptotic_optimal_canonical_sphere_fraction_limit
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_canonical_sphere_fraction_limit
