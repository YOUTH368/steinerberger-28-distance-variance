/- SPDX-License-Identifier: MIT -/
import SharpActualNegativeLevelShape
import NegativeAnnulusHausdorffTransfer
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine nonpositive signed radial-excess sublevel of the upper graph,
restricted to the fixed disk of radius R in the rescaled transverse space. -/
def actualNegativeTopSublevel (K:Set E) (e:E) (he:‖e‖=1) (h R τ:ℝ) : Set ((ℝ∙e)ᗮ) :=
  {x | ‖x‖≤R ∧ (‖axisTopPoint K e he h x‖^2-1)/(2*h)≤-τ}

/-- A genuine graph-wise annular sandwich restricted to a disk containing
the matching radius implies the two set inclusions on that disk. -/
theorem actualNegativeTopSublevel_sandwich_of_pointwise
    (C:Set E) (e:E) (he:‖e‖=1) {h R T τ η:ℝ}
    (hRT:T≤R) (hT:0<T) (hT2:2<T^2)
    (hη:0<η) (hτlo:0<τ-η) (hτhi:τ+η<calibratedNegativeDepth T)
    (hP:∀ x:(ℝ∙e)ᗮ, ‖x‖≤R →
      let Q := (‖axisTopPoint C e he h x‖^2-1)/(2*h)
      ((calibratedNegativeInnerRadius T (τ+η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ+η)) → Q≤-τ) ∧
      (Q≤-τ → (calibratedNegativeInnerRadius T (τ-η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ-η)))) :
    radialAnnulus (calibratedNegativeInnerRadius T (τ+η)) (calibratedNegativeOuterRadius T (τ+η))⊆
      actualNegativeTopSublevel C e he h R τ ∧
    actualNegativeTopSublevel C e he h R τ⊆
      radialAnnulus (calibratedNegativeInnerRadius T (τ-η)) (calibratedNegativeOuterRadius T (τ-η)) := by
  have hinner := calibrated_negative_radial_level_radius_spec hT hT2
       (show 0<τ+η by linarith only [hη,hτlo]) hτhi
  constructor
  · intro x hx
    change calibratedNegativeInnerRadius T (τ+η)≤‖x‖ ∧
      ‖x‖≤calibratedNegativeOuterRadius T (τ+η) at hx
    have hxR : ‖x‖≤R := hx.2.trans (hinner.2.2.1.le.trans hRT)
    exact ⟨hxR,(hP x hxR).1 hx⟩
  · intro x hx
    exact (hP x hx.1).2 hx.2

end OutwardTopGraph

namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual fixed-transverse-disk negative sublevels converge in Hausdorff
distance to the whole calibrated annulus at every level strictly between
the negative minimum and zero. This is not a global angular projection
or a statement about arbitrary radial directions. -/
theorem asymptotic_optimal_actual_negative_annulus_hausdorff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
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
  have hh := asymptotic_optimal_actual_radial_negative_sublevel_sandwich
    e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R hR hη hτlo hτhi'
  filter_upwards [hh] with i hi
  apply actualNegativeTopSublevel_sandwich_of_pointwise _ _ _ hRT hT hT2 hη hτlo hτhi
  intro x hx
  exact (hi x hx).2

end SharpMomentGeometry
#print axioms OutwardTopGraph.actualNegativeTopSublevel_sandwich_of_pointwise
#print axioms SharpMomentGeometry.asymptotic_optimal_actual_negative_annulus_hausdorff
