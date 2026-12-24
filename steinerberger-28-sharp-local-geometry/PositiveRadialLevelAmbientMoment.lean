/- SPDX-License-Identifier: MIT -/
import PositiveRadialLevelCylinderMoment
import SharpAllConvexMomentLower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def positiveRadialLevelMomentCoefficient (e:E) (τ:ℝ) : ℝ :=
  (τ^2/8)*(τ/8)^(Module.finrank ℝ E-1)*outwardVolumeRatio e

theorem positive_radial_level_coefficient_pos (e:E) {τ:ℝ} (hτ:0<τ) : 0<positiveRadialLevelMomentCoefficient e τ := by
  unfold positiveRadialLevelMomentCoefficient outwardVolumeRatio
  have hA : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hW : 0<(volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:(ℝ∙e)ᗮ) zero_lt_one).ne' measure_closedBall_lt_top.ne
  positivity

theorem positive_radial_level_coefficient_direction_independent (e f:E) (he:‖e‖=1) (hf:‖f‖=1) (τ:ℝ) :
    positiveRadialLevelMomentCoefficient e τ=positiveRadialLevelMomentCoefficient f τ := by
  unfold positiveRadialLevelMomentCoefficient outwardVolumeRatio
  rw [InwardCapMoment.transverse_volume_independent e f he hf]

/-- A genuine point at radial height at least h/2 forces a positive
normalized defect in the actual radius-4√h patch of its direction. -/
theorem actual_positive_radial_level_patch_moment_lower
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h r τ:ℝ} (hh:0<h) (hsmall:h≤1/64) (hτ:0<τ) (hτ1:τ≤1) (hr:1+τ*h≤r)
    (hinner:closedBall (0:E) (1-h)⊆K)
    (houter:K⊆closedBall (0:E) (1+h))
    (hapex:r•e∈K) :
    positiveRadialLevelMomentCoefficient e τ≤localAmbientPatchMoment K e h := by
  let L := ℝ∙e
  let F := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  let m := Module.finrank ℝ Lᗮ
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  obtain ⟨_,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have hcont : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have hcP : IsCompact Kp := hc.image hcont
  have hcvP : Convex ℝ Kp := hcv.linear_image F.toLinearMap
  have hpreBall (s:ℝ) (hs:0≤s) : F ⁻¹' ballSquared s=closedBall (0:E) s := by
    ext x
    change (F x).1^2+‖(F x).2‖^2≤s^2 ↔ _
    rw [hN,mem_closedBall,dist_zero_right]
    exact sq_le_sq₀ (norm_nonneg _) hs
  have hiP : ballSquared (1-h)⊆Kp := by
    intro p hp
    have hx : F.symm p∈closedBall (0:E) (1-h) := by
      rw [←hpreBall _ (by linarith)]
      change F (F.symm p)∈ballSquared (1-h)
      simpa only [F.apply_symm_apply] using hp
    exact ⟨F.symm p,hinner hx,F.apply_symm_apply p⟩
  have hoP : Kp⊆ballSquared (1+h) := by
    rintro p ⟨x,hx,rfl⟩
    change x∈F ⁻¹' ballSquared (1+h)
    rw [hpreBall _ (by linarith)]
    exact houter hx
  have haP : (r,(0:Lᗮ))∈Kp := by
    refine ⟨r•e,hapex,?_⟩
    change F (r•e)=_
    rw [map_smul,hFe]
    simp
  have hRaw := positive_radial_level_product_patch_moment_lower Kp hcP hcvP hh hsmall hτ hτ1 hr hiP hoP haP
  change _≤∫ p:ℝ×Lᗮ in localProductPatch (axisProductBody K e he) h,
      |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)) at hRaw
  rw [←local_patch_transport K hc.isClosed e he hh.le] at hRaw
  have he0 : e≠0 := by intro hx; simp [hx] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have H := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm4 : (m:ℝ)+4=(Module.finrank ℝ E:ℝ)+3 := by
    have H : (m:ℝ)+1=(Module.finrank ℝ E:ℝ) := by exact_mod_cast hadd
    linarith
  change h^(((m:ℝ)+4)/2)*((τ^2/8)*(τ/8)^m*W)≤
    ∫ x:E in localAmbientPatch K e h,|‖x‖^2-1| at hRaw
  rw [hm4] at hRaw
  unfold localAmbientPatchMoment
  change positiveRadialLevelMomentCoefficient e τ≤(∫ x:E in localAmbientPatch K e h,|‖x‖^2-1|)/(A*P)
  apply (le_div_iff₀ (mul_pos hA hP)).2
  have heq : positiveRadialLevelMomentCoefficient e τ*(A*P)=P*((τ^2/8)*(τ/8)^m*W) := by
    unfold positiveRadialLevelMomentCoefficient outwardVolumeRatio
    change ((τ^2/8)*(τ/8)^(Module.finrank ℝ E-1)*(W/A))*(A*P)=_
    rw [←hmn]
    field_simp
  rw [heq]
  exact hRaw

end OutwardTopGraph
#print axioms OutwardTopGraph.positive_radial_level_coefficient_pos
#print axioms OutwardTopGraph.positive_radial_level_coefficient_direction_independent
#print axioms OutwardTopGraph.actual_positive_radial_level_patch_moment_lower
