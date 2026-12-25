/- SPDX-License-Identifier: MIT -/
import ActualFreeInballRadius
import FreeInballCenterLimit
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every choice of actual maximal-inball center has the same leading
displacement away from the unique asymptotic outward apex. No finite-h
uniqueness is asserted. -/
theorem asymptotic_optimal_freeInball_center_shift
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e x:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (hBall:∀ᶠ i in l,closedBall (x i) (freeInradius (closure (K i)))⊆closure (K i)) :
    Tendsto (fun i=>‖(unitHausdorff (K i))⁻¹•x i+(dimensionNegativeDepth E/2)•e i‖) l
      (𝓝 0) := by
  obtain ⟨hC,hmin,hup,haw,hbox⟩ :=
    actual_sharp_support_localization_budget e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hBall' : ∀ᶠ i in l,0≤freeInradius (closure (K i)) ∧
      closedBall (x i) (freeInradius (closure (K i)))⊆closure (K i) := by
    filter_upwards [hC,hBall] with i hc hb
    obtain ⟨_,_,hr,_,_,_⟩ := freeInradius_attains (closure (K i)) hc.1 hc.2.1 hc.2.2 e₀ he₀
    exact ⟨hr,hb⟩
  exact freeInball_center_shift_of_support_localization (fun i=>closure (K i))
    (fun i=>unitHausdorff (K i)) e x (dimension_negative_depth_positive hd) hC hPos he
    hBall' hmin hup haw hbox

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_freeInball_center_shift
