/- SPDX-License-Identifier: MIT -/
import SlopeRayCoordinates
import ProjectedNegativeMeasurable
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual unit-ball sector over missing directions in the selected
hemisphere. The origin is excluded explicitly and no sphere area
identification is used. -/
def actualNegativeRayCone (C:Set E) (e:E) (h τ:ℝ) : Set E :=
  {x|x∈closedBall 0 1 ∧ x≠0 ∧ 0≤⟪rayDirection x,e⟫_ℝ ∧
    (1-τ*h)•rayDirection x∉C}

theorem measurableSet_actualNegativeRayCone {C:Set E} (hC:IsClosed C)
    (e:E) (h τ:ℝ) : MeasurableSet (actualNegativeRayCone C e h τ) := by
  have hD : Measurable (rayDirection:E→E) := measurable_rayDirection
  have hInner : Measurable (fun x:E=>⟪rayDirection x,e⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable.comp hD
  have hQ : Measurable (fun x:E=>(1-τ*h)•rayDirection x) :=
    measurable_const.smul hD
  have hA : MeasurableSet {x:E|0≤⟪rayDirection x,e⟫_ℝ} := measurableSet_le measurable_const hInner
  have hB : MeasurableSet {x:E|(1-τ*h)•rayDirection x∉C} :=
    hQ hC.isOpen_compl.measurableSet
  exact isClosed_closedBall.measurableSet.inter
    ((measurableSet_singleton (0:E)).compl.inter (hA.inter hB))

/-- Exact equivalence of a unit ray's missingness and membership of its
transverse projection in the actual missing-ray projection set. -/
theorem projectedNegativeRadialSet_ray_iff (C:Set E) (e:E) (he:‖e‖=1)
    {h τ:ℝ} (hh:0<h) (f:E) (hf:‖f‖=1) (hdot:0≤⟪f,e⟫_ℝ) :
    projectedRayProjection e he h f∈projectedNegativeRadialSet C e he h τ ↔
      (1-τ*h)•f∉C := by
  constructor
  · rintro ⟨g,hg,hgd,hm,hEq⟩
    change projectedRayProjection e he h f=projectedRayProjection e he h g at hEq
    have hF := (projectedRayProjection_inverse e he hh f hf hdot).2
    have hG := (projectedRayProjection_inverse e he hh g hg hgd).2
    have hfg : f=g := by rw [←hF,←hG,hEq]
    rwa [hfg]
  · intro hm
    exact ⟨f,hf,hdot,hm,rfl⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.measurableSet_actualNegativeRayCone
#print axioms SharpMomentGeometry.projectedNegativeRadialSet_ray_iff
