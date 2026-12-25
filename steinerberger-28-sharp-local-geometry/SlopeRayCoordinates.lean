/- SPDX-License-Identifier: MIT -/
import SlopeRadiusScalar
import ProjectedHemisphereChart
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayDirection_norm_eq_one {x:E} (hx:x≠0) : ‖rayDirection x‖=1 := by
  unfold rayDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Actual nonzero ambient ray and exact positive-axis slope relation in
canonical Haar-preserving product coordinates. -/
theorem slopeRay_coordinate_relation (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (x:E) (hx:x≠0)
    (hz:0<(canonicalAxisCoordinates e he x).1) :
    let F := canonicalAxisCoordinates e he
    let f := rayDirection x
    let y := projectedRayProjection e he h f
    ‖f‖=1 ∧ 0<⟪f,e⟫_ℝ ∧ h*‖y‖^2<1 ∧
      ‖(F x).2‖=(F x).1*raySlopeRadius h ‖y‖ := by
  dsimp only
  let F := canonicalAxisCoordinates e he
  let f := rayDirection x
  let y := projectedRayProjection e he h f
  change ‖f‖=1 ∧ 0<⟪f,e⟫_ℝ ∧ h*‖y‖^2<1 ∧
      ‖(F x).2‖=(F x).1*raySlopeRadius h ‖y‖
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  have hf : ‖f‖=1 := rayDirection_norm_eq_one hx
  have hFf : F f=‖x‖⁻¹•F x := by unfold f rayDirection; exact F.map_smul _ _
  have hfst : (F f).1=‖x‖⁻¹*(F x).1 := by rw [hFf]; rfl
  have hfst0 : 0<(F f).1 := by rw [hfst]; positivity
  have hdot : 0<⟪f,e⟫_ℝ := by
    rw [←canonicalAxisCoordinates_fst e he f]
    exact hfst0
  have hs : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hY : Real.sqrt h•y=(F f).2 := by
    unfold y projectedRayProjection
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have hYnorm : Real.sqrt h*‖y‖=‖(F f).2‖ := by
    rw [←hY,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have hYsq : h*‖y‖^2=‖(F f).2‖^2 := by
    rw [←hYnorm,mul_pow,Real.sq_sqrt hh.le]
  obtain ⟨_,_,hNorm⟩ := canonicalAxisCoordinates_data e he
  have hnf := hNorm f
  rw [hf] at hnf
  have hInside : h*‖y‖^2<1 := by
    rw [hYsq]
    nlinarith only [hnf,sq_pos_of_pos hfst0]
  have hden : Real.sqrt (1-h*‖y‖^2)=(F f).1 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hfst0.le).1
    rw [Real.sq_sqrt (by linarith),hYsq]
    linarith only [hnf]
  have hsnd : ‖(F f).2‖=‖x‖⁻¹*‖(F x).2‖ := by
    rw [hFf]
    change ‖‖x‖⁻¹•(F x).2‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hn)]
  refine ⟨hf,hdot,hInside,?_⟩
  unfold raySlopeRadius
  rw [hYnorm,hden,hfst,hsnd]
  have hz' : 0<(F x).1 := hz
  field_simp

/-- Any nonzero ray with endpoint in the upper hemisphere and a projection
strictly inside the scaled disk has strictly positive axial coordinate. -/
theorem slopeRay_positive_axis_of_projection (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (x:E) (hx:x≠0)
    (hdot:0≤⟪rayDirection x,e⟫_ℝ)
    (hInside:h*‖projectedRayProjection e he h (rayDirection x)‖^2<1) :
    0<(canonicalAxisCoordinates e he x).1 := by
  let F := canonicalAxisCoordinates e he
  let f := rayDirection x
  let y := projectedRayProjection e he h f
  have hhf : ‖f‖=1 := rayDirection_norm_eq_one hx
  have hFf : F f=‖x‖⁻¹•F x := by unfold f rayDirection; exact F.map_smul _ _
  have hfst : (F f).1=‖x‖⁻¹*(F x).1 := by rw [hFf]; rfl
  have hchart := (projectedRayProjection_inverse e he hh f hhf hdot).2
  have hFirst : (F f).1=Real.sqrt (1-h*‖y‖^2) := by
    rw [←hchart]
    change (F (F.symm _)).1=_
    rw [F.apply_symm_apply]
  have hfpos : 0<(F f).1 := by
    rw [hFirst]
    exact Real.sqrt_pos.2 (by linarith)
  rw [hfst] at hfpos
  exact pos_of_mul_pos_right hfpos (inv_nonneg.mpr (norm_nonneg _))

end SharpMomentGeometry
#print axioms SharpMomentGeometry.rayDirection_norm_eq_one
#print axioms SharpMomentGeometry.slopeRay_coordinate_relation
#print axioms SharpMomentGeometry.slopeRay_positive_axis_of_projection
