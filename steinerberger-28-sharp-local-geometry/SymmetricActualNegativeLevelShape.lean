/- SPDX-License-Identifier: MIT -/
import SharpActualNegativeLevelShape
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The symmetric sharp branch has the same calibrated negative sublevel
annulus on each fixed transverse disk at an attaining tip, despite the
doubling of the sharp variance coefficient for the class. -/
theorem symmetric_asymptotic_optimal_actual_radial_negative_sublevel_sandwich
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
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
  have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR η hη
  filter_upwards [hProf] with i hi
  intro x hx
  obtain ⟨hMem,hErr⟩ := hi x hx
  exact ⟨hMem,negative_annulus_sandwich_of_signed_error (e i) (he i) hd hη hτlo hτhi x _ hErr⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_radial_negative_sublevel_sandwich
