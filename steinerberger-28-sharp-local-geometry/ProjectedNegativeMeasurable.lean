/- SPDX-License-Identifier: MIT -/
import ProjectedHemisphereChart
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem continuous_projectedRayChart (e:E) (he:‖e‖=1) (h:ℝ) :
    Continuous (projectedRayChart e he h) := by
  unfold projectedRayChart
  have hF : Continuous (canonicalAxisCoordinates e he).symm :=
    (canonicalAxisCoordinates e he).symm.toLinearMap.continuous_of_finiteDimensional
  apply hF.comp
  fun_prop

theorem continuous_projectedRayProjection (e:E) (he:‖e‖=1) (h:ℝ) :
    Continuous (projectedRayProjection e he h) := by
  unfold projectedRayProjection
  have hF : Continuous (canonicalAxisCoordinates e he) :=
    (canonicalAxisCoordinates e he).toLinearMap.continuous_of_finiteDimensional
  exact (continuous_const : Continuous (fun _ : E => (Real.sqrt h)⁻¹)).smul (continuous_snd.comp hF)

/-- The existentially defined true projected missing-ray set equals a
closed transverse disk intersected with a continuous preimage of the
complement of the original body. No regularity of C is required here. -/
theorem projectedNegativeRadialSet_eq_chart_preimage
    (C:Set E) (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) :
    projectedNegativeRadialSet C e he h τ =
      {y:(ℝ∙e)ᗮ | h*‖y‖^2≤1} ∩
      (fun y=> (1-τ*h)•projectedRayChart e he h y) ⁻¹' Cᶜ := by
  ext y
  constructor
  · rintro ⟨f,hf,hdot,hm,hy⟩
    change y=projectedRayProjection e he h f at hy
    obtain ⟨hY,hF⟩ := projectedRayProjection_inverse e he hh f hf hdot
    rw [hy]
    refine ⟨hY,?_⟩
    change (1-τ*h)•projectedRayChart e he h (projectedRayProjection e he h f)∉C
    rw [hF]
    exact hm
  · rintro ⟨hy,hm⟩
    change h*‖y‖^2≤1 at hy
    change (1-τ*h)•projectedRayChart e he h y∉C at hm
    obtain ⟨hf,hdot,hproj⟩ := projectedRayChart_is_unit e he hh y hy
    exact ⟨projectedRayChart e he h y,hf,hdot,hm,hproj.symm⟩

/-- Actual projected inward-deficiency region is a Borel set for every
positive scale and every real threshold whenever the original body is
closed. In particular its transverse Haar measure is well defined
without a measurability assumption on an existential projection. -/
theorem measurableSet_projectedNegativeRadialSet
    {C:Set E} (hC:IsClosed C) (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) :
    MeasurableSet (projectedNegativeRadialSet C e he h τ) := by
  rw [projectedNegativeRadialSet_eq_chart_preimage C e he hh]
  have hD : IsClosed {y:(ℝ∙e)ᗮ | h*‖y‖^2≤1} :=
    isClosed_le (show Continuous (fun y:(ℝ∙e)ᗮ=>h*‖y‖^2) by fun_prop) continuous_const
  have hQ : Continuous (fun y=> (1-τ*h)•projectedRayChart e he h y) :=
    continuous_const.smul (continuous_projectedRayChart e he h)
  exact hD.measurableSet.inter (hC.isOpen_compl.preimage hQ).measurableSet

theorem measurableSet_actual_projectedNegativeRadialSet
    (K:Set E) (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) :
    MeasurableSet (projectedNegativeRadialSet (closure K) e he h τ) :=
  measurableSet_projectedNegativeRadialSet isClosed_closure e he hh

end SharpMomentGeometry
#print axioms SharpMomentGeometry.continuous_projectedRayChart
#print axioms SharpMomentGeometry.continuous_projectedRayProjection
#print axioms SharpMomentGeometry.projectedNegativeRadialSet_eq_chart_preimage
#print axioms SharpMomentGeometry.measurableSet_projectedNegativeRadialSet
#print axioms SharpMomentGeometry.measurableSet_actual_projectedNegativeRadialSet
