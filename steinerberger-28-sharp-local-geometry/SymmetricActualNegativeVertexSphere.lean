/- SPDX-License-Identifier: MIT -/
import NegativeVertexSphere
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All angular directions on the limiting vertex sphere belong eventually
to the genuine relaxed near-minimum set, and that whole set is within
Hausdorff distance sqrt(4η) of the sphere. This uses a positive relaxation
η and does not assert nonemptiness at the exact limiting depth. -/
theorem symmetric_asymptotic_optimal_actual_negative_vertex_sphere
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
    {η:ℝ} (hη:0<η)
    (hTol:η+η<calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hSmall:Real.sqrt (2*(η+η))<calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let c := calibratedNegativeVertex T
    let D := calibratedNegativeDepth T
    ∀ᶠ i in l,
      let Q := fun x:((ℝ∙e i)ᗮ)=>
        (‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
          (2*unitHausdorff (K i))
      let S : Set ((ℝ∙e i)ᗮ) := {x|‖x‖≤R ∧ Q x≤-D+η}
      let V : Set ((ℝ∙e i)ᗮ) := {x|‖x‖=c}
      V.Nonempty ∧ V⊆S ∧ hausdorffDist S V≤Real.sqrt (2*(η+η)) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<calibratedRadius d := by unfold calibratedRadius; positivity
  have hR : 0≤R := hT.le.trans hRT
  have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR η hη
  filter_upwards [hProf] with i hi
  apply negative_vertex_sphere_hausdorff (e i) (he i) hd hRT _ hη hTol hSmall
  intro x hx
  exact (hi x hx).2

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_negative_vertex_sphere
