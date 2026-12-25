/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeDimension
import SharpActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual limiting signed radial-excess function is calibrated to T
and has exactly the stated negative sublevel annulus, independent of axis. -/
theorem calibrated_radial_profile_negative_level_iff (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E)
    {τ:ℝ} (hτ:0<τ)
    (hτhi:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (x:(ℝ∙e)ᗮ) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    calibratedRadialExcessProfile e x ≤ -τ ↔
      calibratedNegativeInnerRadius T τ ≤ ‖x‖ ∧ ‖x‖ ≤ calibratedNegativeOuterRadius T τ := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  rw [calibrated_radial_excess_formula e he hd x]
  change calibratedRadialValue T ‖x‖≤-τ ↔ _
  exact (calibratedNegativeDimension_radius_spec hd0 hτ hτhi).2.2.2.2.2 _ (norm_nonneg x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Uniform signed radial error η transfers a level −τ to an inner and outer
annular sandwich. This lemma is shared by unrestricted and symmetric bodies. -/
theorem negative_annulus_sandwich_of_signed_error (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E)
    {τ η:ℝ} (hη:0<η) (hτlo:0<τ-η)
    (hτhi:τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (x:(ℝ∙e)ᗮ) (Q:ℝ) (hErr:|Q-calibratedRadialExcessProfile e x|<η) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ((calibratedNegativeInnerRadius T (τ+η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ+η)) → Q≤-τ) ∧
    (Q≤-τ → (calibratedNegativeInnerRadius T (τ-η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ-η))) := by
  dsimp only
  have hErr' := abs_lt.mp hErr
  constructor
  · intro hrad
    have hlevel := (calibrated_radial_profile_negative_level_iff e he hd
        (show 0<τ+η by linarith) hτhi x).2 hrad
    linarith only [hlevel,hErr'.2]
  · intro hQ
    apply (calibrated_radial_profile_negative_level_iff e he hd hτlo
      (show τ-η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) by linarith only [hη,hτhi]) x).1
    linarith only [hQ,hErr'.1]

end OutwardTopGraph

namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An asymptotically optimal sequence has the negative sublevel annular
sandwich on every fixed transverse disk, with the genuine upper graph
point lying in the closure of the corresponding body. -/
theorem asymptotic_optimal_actual_radial_negative_sublevel_sandwich
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R) {τ η:ℝ} (hη:0<η) (hτlo:0<τ-η)
    (hτhi:τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      let p := axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x
      let Q := (‖p‖^2-1)/(2*unitHausdorff (K i))
      p∈closure (K i) ∧
        ((calibratedNegativeInnerRadius T (τ+η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ+η)) → Q≤-τ) ∧
        (Q≤-τ → (calibratedNegativeInnerRadius T (τ-η)≤‖x‖ ∧ ‖x‖≤calibratedNegativeOuterRadius T (τ-η))) := by
  dsimp only
  have hProf := asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R hR η hη
  filter_upwards [hProf] with i hi
  intro x hx
  obtain ⟨hMem,hErr⟩ := hi x hx
  exact ⟨hMem,negative_annulus_sandwich_of_signed_error (e i) (he i) hd hη hτlo hτhi x _ hErr⟩

end SharpMomentGeometry
#print axioms OutwardTopGraph.calibrated_radial_profile_negative_level_iff
#print axioms OutwardTopGraph.negative_annulus_sandwich_of_signed_error
#print axioms SharpMomentGeometry.asymptotic_optimal_actual_radial_negative_sublevel_sandwich
