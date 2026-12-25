/- SPDX-License-Identifier: MIT -/
import NegativeProjectedAnnulus
import NegativeRadialLevelAxisBound
import SymmetricNegativeRadialLevelAxisBound
import SymmetricActualNegativeLevelShape
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem threshold_le_one {d τ:ℝ} (hd:2≤d) (hτ:τ<1/(d*(d+2))) : τ≤1 := by
  have hc : 1≤d*(d+2) := by nlinarith
  exact hτ.le.trans ((div_le_one (by positivity : 0<d*(d+2))).2 hc)

/-- The true global inward radial deficiency directions, projected at scale
sqrt(h), converge to the full calibrated annulus in the unrestricted
asymptotically sharp class. This does not assert finite-h circularity. -/
theorem asymptotic_optimal_projected_negative_radial_annulus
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
    Tendsto (fun i=>hausdorffDist
      (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ)
      (radialAnnulus (calibratedNegativeInnerRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ)
        (calibratedNegativeOuterRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ))) l (𝓝 0) := by
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hBound := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ (threshold_le_one hd' hτD)
  refine projected_negative_radial_annulus_of_localization hd K hAdm hPos hH e he hτ hτD ?_ ?_
  · filter_upwards [hBound,hPos] with i hb hp
    rintro y ⟨f,hf,hdot,hmiss,rfl⟩
    exact negative_proj_norm_le_chord (e i) f (he i) hp (hb f hf hmiss)
  · intro δ hδ
    have hProf := asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hProf] with i hi
    intro x hx
    exact (hi x hx).2

/-- The same genuine annular limit on a positively oriented hemisphere of
the centrally symmetric antipodal sharp class. -/
theorem symmetric_asymptotic_optimal_projected_negative_radial_annulus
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
    Tendsto (fun i=>hausdorffDist
      (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ)
      (radialAnnulus (calibratedNegativeInnerRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ)
        (calibratedNegativeOuterRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ))) l (𝓝 0) := by
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hBound := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ (threshold_le_one hd' hτD)
  refine projected_negative_radial_annulus_of_localization hd K hAdm hPos hH e he hτ hτD ?_ ?_
  · filter_upwards [hBound,hPos] with i hb hp
    rintro y ⟨f,hf,hdot,hmiss,rfl⟩
    have H := hb f hf hmiss
    rw [projective_chord_eq_oriented (e i) f (he i) hf hdot] at H
    exact negative_proj_norm_le_chord (e i) f (he i) hp H
  · intro δ hδ
    have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hProf] with i hi
    intro x hx
    exact (hi x hx).2

#print axioms asymptotic_optimal_projected_negative_radial_annulus
#print axioms symmetric_asymptotic_optimal_projected_negative_radial_annulus
end SharpMomentGeometry
