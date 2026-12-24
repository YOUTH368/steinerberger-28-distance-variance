/- SPDX-License-Identifier: MIT -/
import SharpActualRadialLevelShape
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact disk sandwich for a positive radial-excess level of the actual
upper graph. Thresholds can be arbitrarily close to the prescribed level,
and the underlying top points are true points of the body. -/
theorem symmetric_asymptotic_optimal_actual_radial_superlevel_sandwich
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R) {τ η:ℝ} (hη:0<η) (hτlo:0<τ-η) (hτhi:τ+η<1) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      let p := axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x
      let Q := (‖p‖^2-1)/(2*unitHausdorff (K i))
      p∈closure (K i) ∧
        (‖x‖≤calibratedRadialLevelRadius T (τ+η) → τ≤Q) ∧
        (τ≤Q → ‖x‖≤calibratedRadialLevelRadius T (τ-η)) := by
  dsimp only
  have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR η hη
  filter_upwards [hProf] with i hi
  intro x hx
  obtain ⟨hMem,hErr⟩ := hi x hx
  have hErr' := abs_lt.mp hErr
  refine ⟨hMem,?_,?_⟩
  · intro hrad
    have hlevel := (calibrated_radial_profile_level_iff (e i) (he i) hd
      (show 0<τ+η by linarith) hτhi x).2 hrad
    linarith only [hlevel,hErr'.1]
  · intro hQ
    apply (calibrated_radial_profile_level_iff (e i) (he i) hd hτlo (show τ-η<1 by linarith) x).1
    linarith only [hQ,hErr'.2]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_radial_superlevel_sandwich
