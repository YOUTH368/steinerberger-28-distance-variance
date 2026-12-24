/- SPDX-License-Identifier: MIT -/
import OutwardAmbientTransport
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed, actual Haar-isometric axis coordinate system, obtained from
the already proved orthogonal decomposition theorem. -/
def canonicalAxisCoordinates (e:E) (he:‖e‖=1) : E ≃ₗ[ℝ] ℝ×(ℝ∙e)ᗮ :=
  Classical.choose (ambient_axis_linear_coordinates e he)

theorem canonicalAxisCoordinates_data (e:E) (he:‖e‖=1) :
    let F := canonicalAxisCoordinates e he
    MeasurePreserving F (volume:Measure E)
      ((volume:Measure ℝ).prod (volume:Measure (ℝ∙e)ᗮ)) ∧
    F e=(1,0) ∧ (∀ x:E,(F x).1^2+‖(F x).2‖^2=‖x‖^2) :=
  Classical.choose_spec (ambient_axis_linear_coordinates e he)

/-- Actual product image of the ambient body in the fixed axis coordinates. -/
def axisProductBody (K:Set E) (e:E) (he:‖e‖=1) : Set (ℝ×(ℝ∙e)ᗮ) :=
  canonicalAxisCoordinates e he '' K

/-- Every actual ambient compact convex body with a unit-ball annulus and
outward apex transports to a compact convex product body satisfying the
same squared-ball and apex conditions, preserving the full actual weighted
symmetric-difference integral. -/
theorem ambient_apex_transport_of_coordinates (K : Set E) (hc : IsCompact K) (hcv : Convex ℝ K)
    (e:E) (F : E ≃ₗ[ℝ] ℝ × (ℝ∙e)ᗮ)
    (hF:MeasurePreserving F (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure (ℝ∙e)ᗮ)))
    (hFe:F e=(1,0)) (hN:∀ x:E,(F x).1^2+‖(F x).2‖^2=‖x‖^2) {h : ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hinner : closedBall (0:E) (1-h) ⊆ K)
    (houter : K⊆closedBall (0:E) (1+h))
    (hapex : (1+h) • e∈K) :
    let L : Submodule ℝ E := ℝ ∙ e
    let Kp : Set (ℝ × Lᗮ) := F '' K;
      IsCompact Kp ∧ Convex ℝ Kp ∧
      ballSquared (1-h)⊆Kp ∧ Kp⊆ballSquared (1+h) ∧
      (1+h,0)∈Kp ∧
      (∫ x:E in (K\closedBall 0 1)∪(closedBall 0 1\K), |‖x‖^2-1|) =
        (∫ x : ℝ × Lᗮ in (Kp\ballSquared 1)∪(ballSquared 1\Kp),
          |x.1^2+‖x.2‖^2-1| ∂((volume : Measure ℝ).prod (volume : Measure Lᗮ))) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  let Kp := F '' K
  have hcont : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have hcP : IsCompact Kp := hc.image hcont
  have hcvP : Convex ℝ Kp := hcv.linear_image F.toLinearMap
  have hpreBall (r:ℝ) (hr:0≤r) : F ⁻¹' ballSquared r=closedBall (0:E) r := by
    ext x
    change (F x).1^2+‖(F x).2‖^2≤r^2 ↔ _
    rw [hN,mem_closedBall,dist_zero_right]
    exact sq_le_sq₀ (norm_nonneg _) hr
  have hpreK : F ⁻¹' Kp=K := Set.preimage_image_eq _ F.injective
  refine ⟨hcP,hcvP,?_,?_,?_,?_⟩
  · intro p hp
    have hx : F.symm p ∈ closedBall (0:E) (1-h) := by
      rw [←hpreBall _ (by linarith)]
      change F (F.symm p) ∈ ballSquared (1-h)
      simpa only [F.apply_symm_apply] using hp
    exact ⟨F.symm p,hinner hx,F.apply_symm_apply p⟩
  · rintro p ⟨x,hx,rfl⟩
    change x∈F ⁻¹' ballSquared (1+h)
    rw [hpreBall _ (by linarith)]
    exact houter hx
  · refine ⟨(1+h)•e,hapex,?_⟩
    rw [map_smul,hFe]
    simp
  · let S := (Kp\ballSquared 1)∪(ballSquared 1\Kp)
    let f : ℝ×Lᗮ→ℝ := fun x => |x.1^2+‖x.2‖^2-1|
    have hB : MeasurableSet (ballSquared (E:=Lᗮ) 1) :=
      (isClosed_le (show Continuous (fun p : ℝ×Lᗮ => p.1^2+‖p.2‖^2) by fun_prop)
        continuous_const).measurableSet
    have hS : MeasurableSet S := (hcP.isClosed.measurableSet.diff hB).union
      (hB.diff hcP.isClosed.measurableSet)
    have hpre : F ⁻¹' S=(K\closedBall 0 1)∪(closedBall 0 1\K) := by
      unfold S
      rw [preimage_union,preimage_sdiff,preimage_sdiff,hpreK,hpreBall 1 zero_le_one]
    have hf : AEStronglyMeasurable f ((volume : Measure E).map F) := by
      apply Continuous.aestronglyMeasurable
      unfold f; fun_prop
    have hmap := setIntegral_map (μ:=(volume : Measure E)) hS hf hF.measurable.aemeasurable
    rw [hF.map_eq,hpre] at hmap
    have hEq (x:E) : f (F x)=|‖x‖^2-1| := by unfold f; rw [hN]
    simp_rw [hEq] at hmap
    exact hmap.symm

end OutwardTopGraph
#print axioms OutwardTopGraph.canonicalAxisCoordinates_data
#print axioms OutwardTopGraph.ambient_apex_transport_of_coordinates
