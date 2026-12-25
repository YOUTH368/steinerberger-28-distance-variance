/- SPDX-License-Identifier: MIT -/
import NegativeProfileNearMinimum
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine squared-radius excess on a fixed disk containing the
matching radius has its infimum asymptotic to the precise negative depth.
The infimum refers to the upper graph, not the whole radial boundary. -/
theorem symmetric_asymptotic_optimal_actual_negative_depth
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hRT:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    let Q := fun i (x:((ℝ∙e i)ᗮ)) =>
      (‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))
    Tendsto (fun i=>sInf (Q i '' closedBall 0 R)) l
      (𝓝 (-1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<calibratedRadius d := by unfold calibratedRadius; positivity
  have hR : 0≤R := hT.le.trans hRT
  have hD := calibratedNegativeDepth_dimension hd0
  have heq : -(1:ℝ)/(d*(d+2)) = -calibratedNegativeDepth (calibratedRadius d) := by rw [hD,neg_div]
  rw [show -(1:ℝ)/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) = -calibratedNegativeDepth (calibratedRadius d) from heq]
  apply calibrated_actual_infimum_tendsto e he hd R hRT
  intro ε hε
  have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR ε hε
  filter_upwards [hProf] with i hi
  intro x hx
  exact (hi x hx).2

/-- Every sequence of genuine upper graph points on a fixed transverse
disk that attains the limiting negative depth approaches the calibrated
vertex radius. -/
theorem symmetric_asymptotic_optimal_actual_near_negative_min_radius
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R)
    (x:∀ i,((ℝ∙e i)ᗮ)) (hx:∀ᶠ i in l,‖x i‖≤R)
    (hMin:Tendsto (fun i=>
      (‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) (x i)‖^2-1)/
        (2*unitHausdorff (K i))) l
      (𝓝 (-1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))))) :
    Tendsto (fun i=>‖x i‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let d:ℝ := Module.finrank ℝ E
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  refine calibrated_actual_near_min_radius_tendsto e he hd R
    (fun i y=>(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) y‖^2-1)/
        (2*unitHausdorff (K i))) ?_ x hx ?_
  · intro ε hε
    have hProf := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR ε hε
    filter_upwards [hProf] with i hi
    intro y hy
    exact (hi y hy).2
  · rw [calibratedNegativeDepth_dimension hd0,← neg_div]
    exact hMin

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_negative_depth
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_near_negative_min_radius
