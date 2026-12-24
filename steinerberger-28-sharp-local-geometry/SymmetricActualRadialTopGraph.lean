/- SPDX-License-Identifier: MIT -/
import SharpActualRadialTopGraph
import SymmetricAsymptoticRadialProfile
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual radial norm of the graph points converges to the limiting signed
radial profile, with genuine body membership uniformly on every fixed disk. -/
theorem symmetric_asymptotic_optimal_actual_radial_top_profile
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x∈closure (K i) ∧
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<ε := by
  have hMem := actual_axis_top_points_eventually_mem K hAdm hPos hH e he R
  have hProf := symmetric_asymptotic_optimal_radial_profile_locally_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R hR ε hε
  filter_upwards [hMem,hProf,hPos] with i hm hp hpos
  intro x hx
  refine ⟨(hm x hx).1,?_⟩
  rw [axis_top_point_radial_excess_eq _ _ _ hpos x]
  exact hp x hx

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_radial_top_profile
