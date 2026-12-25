/- SPDX-License-Identifier: MIT -/
import SharpActualNegativeAnnulusHausdorff
import SymmetricActualNegativeLevelShape
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Symmetric sharp branch: the actual negative sublevel sets on any fixed
disk containing the matching radius have the same calibrated Hausdorff
annulus limit at each attaining tip. -/
theorem symmetric_asymptotic_optimal_actual_negative_annulus_hausdorff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hRT:calibratedRadius (Module.finrank ℝ E:ℝ)≤R)
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    Tendsto (fun i=>hausdorffDist
      (actualNegativeTopSublevel (closure (K i)) (e i) (he i) (unitHausdorff (K i)) R τ)
      (radialAnnulus (calibratedNegativeInnerRadius T τ) (calibratedNegativeOuterRadius T τ))) l (𝓝 0) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : 2<T^2 := calibratedRadius_sq_gt_two hd0
  have hdepth : calibratedNegativeDepth T=1/(d*(d+2)) := calibratedNegativeDepth_dimension hd0
  have hτD' : τ<calibratedNegativeDepth T := by rw [hdepth]; exact hτD
  have hR : 0≤R := hT.le.trans hRT
  apply negative_annuli_tendsto_of_eventually_sandwich e _ hT hT2 hτ hτD'
  intro η hη hτlo hτhi
  have hτhi' : τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) := by
    rw [hdepth] at hτhi
    exact hτhi
  have hh := symmetric_asymptotic_optimal_actual_radial_negative_sublevel_sandwich
    e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR hη hτlo hτhi'
  filter_upwards [hh] with i hi
  apply actualNegativeTopSublevel_sandwich_of_pointwise _ _ _ hRT hT hT2 hη hτlo hτhi
  intro x hx
  exact (hi x hx).2

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_negative_annulus_hausdorff
