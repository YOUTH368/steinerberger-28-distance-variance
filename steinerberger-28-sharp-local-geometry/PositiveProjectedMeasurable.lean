/- SPDX-License-Identifier: MIT -/
import PositiveProjectedRayMembership
import SymmetricProjectedDisk
import ProjectedNegativeMeasurable
import NegativeRadialUnitAnnulus
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact chart preimage for actual positive radial superlevels. Convexity
and the presence of zero allow the existential larger-radius witness to
be replaced by membership at the exact prescribed test radius. -/
theorem projectedPositiveRadialSet_eq_chart_preimage
    (C:Set E) (hcv:Convex ℝ C) (hzero:(0:E)∈C)
    (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) (hs:0<1+τ*h) :
    projectedPositiveRadialSet C e he h τ =
      {y:(ℝ∙e)ᗮ | h*‖y‖^2≤1} ∩
      (fun y=> (1+τ*h)•projectedRayChart e he h y) ⁻¹' C := by
  ext y
  constructor
  · rintro ⟨f,hf,hdot,⟨r,hr,hm⟩,hy⟩
    change y=projectedRayProjection e he h f at hy
    obtain ⟨hY,hF⟩ := projectedRayProjection_inverse e he hh f hf hdot
    rw [hy]
    refine ⟨hY,?_⟩
    change (1+τ*h)•projectedRayChart e he h (projectedRayProjection e he h f)∈C
    rw [hF]
    exact radial_mem_of_larger_radius C hcv hzero hs hr f hm
  · rintro ⟨hy,hm⟩
    change h*‖y‖^2≤1 at hy
    change (1+τ*h)•projectedRayChart e he h y∈C at hm
    obtain ⟨hf,hdot,hproj⟩ := projectedRayChart_is_unit e he hh y hy
    exact ⟨projectedRayChart e he h y,hf,hdot,⟨1+τ*h,le_rfl,hm⟩,hproj.symm⟩

/-- The actual projected positive set is closed (and hence Borel), not
merely an existential image, under the stated radial convexity conditions. -/
theorem isClosed_projectedPositiveRadialSet
    {C:Set E} (hC:IsClosed C) (hcv:Convex ℝ C) (hzero:(0:E)∈C)
    (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) (hs:0<1+τ*h) :
    IsClosed (projectedPositiveRadialSet C e he h τ) := by
  rw [projectedPositiveRadialSet_eq_chart_preimage C hcv hzero e he hh hs]
  have hD : IsClosed {y:(ℝ∙e)ᗮ | h*‖y‖^2≤1} :=
    isClosed_le (show Continuous (fun y:(ℝ∙e)ᗮ=>h*‖y‖^2) by fun_prop) continuous_const
  have hQ : Continuous (fun y=> (1+τ*h)•projectedRayChart e he h y) :=
    continuous_const.smul (continuous_projectedRayChart e he h)
  exact hD.inter (hC.preimage hQ)

theorem measurableSet_projectedPositiveRadialSet
    {C:Set E} (hC:IsClosed C) (hcv:Convex ℝ C) (hzero:(0:E)∈C)
    (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h) (hs:0<1+τ*h) :
    MeasurableSet (projectedPositiveRadialSet C e he h τ) :=
  (isClosed_projectedPositiveRadialSet hC hcv hzero e he hh hs).measurableSet

/-- At the genuine Hausdorff scale, admissibility and h<1 ensure zero
lies in the actual closure. The positive projected set is therefore Borel. -/
theorem measurableSet_actual_projectedPositiveRadialSet
    (K:Set E) (hAdm:unitAdmissible K) (hPos:0<unitHausdorff K)
    (hSmall:unitHausdorff K<1) (e:E) (he:‖e‖=1) {τ:ℝ} (hτ:0≤τ) :
    MeasurableSet (projectedPositiveRadialSet (closure K) e he (unitHausdorff K) τ) := by
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  have hzero : (0:E)∈closure K := hi (by rw [mem_closedBall,dist_self]; linarith)
  have hs : 0<1+τ*unitHausdorff K := by positivity
  exact measurableSet_projectedPositiveRadialSet isClosed_closure hcv hzero e he hPos hs

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projectedPositiveRadialSet_eq_chart_preimage
#print axioms SharpMomentGeometry.isClosed_projectedPositiveRadialSet
#print axioms SharpMomentGeometry.measurableSet_projectedPositiveRadialSet
#print axioms SharpMomentGeometry.measurableSet_actual_projectedPositiveRadialSet
