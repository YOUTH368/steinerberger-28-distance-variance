/- SPDX-License-Identifier: MIT -/
import ProjectedNegativeMeasurable
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact homeomorphism between the closed scaled transverse disk and
the upper unit hemisphere, valid at the equator too. In particular the
actual projected missing-ray set is the pullback of the genuine missing
directions through this inverse chart. -/
def projectedRayHemisphereHomeomorph (e:E) (he:‖e‖=1)
    (h:ℝ) (hh:0<h) :
    {y:(ℝ∙e)ᗮ // h*‖y‖^2≤1} ≃ₜ {f:E // ‖f‖=1 ∧ 0≤⟪f,e⟫_ℝ} where
  toFun y := ⟨projectedRayChart e he h y.1,
    (projectedRayChart_is_unit e he hh y.1 y.2).1,
    (projectedRayChart_is_unit e he hh y.1 y.2).2.1⟩
  invFun f := ⟨projectedRayProjection e he h f.1,
    (projectedRayProjection_inverse e he hh f.1 f.2.1 f.2.2).1⟩
  left_inv y := by
    apply Subtype.ext
    exact (projectedRayChart_is_unit e he hh y.1 y.2).2.2
  right_inv f := by
    apply Subtype.ext
    exact (projectedRayProjection_inverse e he hh f.1 f.2.1 f.2.2).2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_projectedRayChart e he h).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_projectedRayProjection e he h).comp continuous_subtype_val

/-- If the true projected set does not reach the equator at this scale,
it is open in the entire transverse space, not merely relatively open
in the closed disk. -/
theorem isOpen_projectedNegativeRadialSet_of_inside
    {C:Set E} (hC:IsClosed C) (e:E) (he:‖e‖=1) {h τ:ℝ} (hh:0<h)
    (hinside:∀ y∈projectedNegativeRadialSet C e he h τ,h*‖y‖^2<1) :
    IsOpen (projectedNegativeRadialSet C e he h τ) := by
  have hEq : projectedNegativeRadialSet C e he h τ =
    {y:(ℝ∙e)ᗮ|h*‖y‖^2<1} ∩
      (fun y=>(1-τ*h)•projectedRayChart e he h y) ⁻¹' Cᶜ := by
    ext y
    constructor
    · intro hy
      have h := hinside y hy
      rw [projectedNegativeRadialSet_eq_chart_preimage C e he hh] at hy
      exact ⟨h,hy.2⟩
    · intro hy
      rw [projectedNegativeRadialSet_eq_chart_preimage C e he hh]
      exact ⟨show h*‖y‖^2≤1 from le_of_lt hy.1,hy.2⟩
  rw [hEq]
  have hD : IsOpen {y:(ℝ∙e)ᗮ|h*‖y‖^2<1} :=
    isOpen_lt (show Continuous (fun y:(ℝ∙e)ᗮ=>h*‖y‖^2) by fun_prop) continuous_const
  have hQ : Continuous (fun y=> (1-τ*h)•projectedRayChart e he h y) :=
    continuous_const.smul (continuous_projectedRayChart e he h)
  exact hD.inter (hC.isOpen_compl.preimage hQ)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projectedRayHemisphereHomeomorph
#print axioms SharpMomentGeometry.isOpen_projectedNegativeRadialSet_of_inside
