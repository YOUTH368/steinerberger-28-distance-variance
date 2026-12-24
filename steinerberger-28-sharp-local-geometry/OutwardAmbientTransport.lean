/- SPDX-License-Identifier: MIT -/
import OutwardProductDefectLower
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual Haar-preserving linear coordinate equivalence, decomposing the
specified unit apex direction from its orthogonal complement. -/
theorem ambient_axis_linear_coordinates (e : E) (he : ‖e‖=1) :
    let L : Submodule ℝ E := ℝ ∙ e
    ∃ F : E ≃ₗ[ℝ] ℝ × Lᗮ,
      MeasurePreserving F (volume : Measure E)
        ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) ∧
      F e=(1,0) ∧ (∀ x, (F x).1^2+‖(F x).2‖^2=‖x‖^2) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  let J : E ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) := L.orthogonalDecomposition
  let G : E → L × Lᗮ := fun x => WithLp.ofLp (J x)
  have hG : MeasurePreserving G (volume : Measure E) (volume : Measure (L × Lᗮ)) :=
    (WithLp.volume_preserving_ofLp L Lᗮ).comp J.measurePreserving
  let A : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  let F : E ≃ₗ[ℝ] ℝ × Lᗮ :=
    (J.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (L × Lᗮ))).trans
      (A.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ Lᗮ))
  have hG' : MeasurePreserving G (volume : Measure E)
      ((volume : Measure L).prod (volume : Measure Lᗮ)) := by rwa [←Measure.volume_eq_prod]
  have hP := A.symm.measurePreserving.prod (MeasurePreserving.id (volume : Measure Lᗮ))
  have hF : MeasurePreserving F (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) := hP.comp hG'
  have hdecomp (x:E) : ((G x).1:E)+((G x).2:E)=x := J.symm_apply_apply x
  have hA (x:E) : ((F x).1 • e : E)=((G x).1:E) :=
    congrArg Subtype.val (A.apply_symm_apply (G x).1)
  have hdecomp' (x:E) : (F x).1 • e + ((F x).2:E) = x := by rw [hA]; exact hdecomp x
  have horth (x:E) : ⟪e,((F x).2:E)⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F x).2.property
  have hax (x:E) : (F x).1=⟪e,x⟫_ℝ := by
    conv_rhs => rw [←hdecomp' x]
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,horth]
    ring
  have hnorm (x:E) : (F x).1^2+‖(F x).2‖^2=‖x‖^2 := by
    have ho : ⟪(F x).1 • e,((F x).2:E)⟫_ℝ=0 := by rw [real_inner_smul_left,horth,mul_zero]
    have hN := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [hdecomp',norm_smul,Real.norm_eq_abs,he,mul_one] at hN
    simp only [←pow_two,sq_abs] at hN
    exact hN.symm
  refine ⟨F,hF,?_,hnorm⟩
  have hax' : (F e).1=1 := by rw [hax,real_inner_self_eq_norm_sq,he]; norm_num
  have hn := hnorm e
  rw [hax',he] at hn
  have he2 : (F e).2=0 := by
    apply norm_eq_zero.mp
    nlinarith
  exact Prod.ext hax' he2

/-- Every actual ambient compact convex body with a unit-ball annulus and
outward apex transports to a compact convex product body satisfying the
same squared-ball and apex conditions, preserving the full actual weighted
symmetric-difference integral. -/
theorem ambient_apex_transport (K : Set E) (hc : IsCompact K) (hcv : Convex ℝ K)
    (e:E) (he : ‖e‖=1) {h : ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hinner : closedBall (0:E) (1-h) ⊆ K)
    (houter : K⊆closedBall (0:E) (1+h))
    (hapex : (1+h) • e∈K) :
    let L : Submodule ℝ E := ℝ ∙ e
    ∃ Kp : Set (ℝ × Lᗮ),
      IsCompact Kp ∧ Convex ℝ Kp ∧
      ballSquared (1-h)⊆Kp ∧ Kp⊆ballSquared (1+h) ∧
      (1+h,0)∈Kp ∧
      (∫ x:E in (K\closedBall 0 1)∪(closedBall 0 1\K), |‖x‖^2-1|) =
        (∫ x : ℝ × Lᗮ in (Kp\ballSquared 1)∪(ballSquared 1\Kp),
          |x.1^2+‖x.2‖^2-1| ∂((volume : Measure ℝ).prod (volume : Measure Lᗮ))) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨F,hF,hFe,hN⟩ := ambient_axis_linear_coordinates e he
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
  refine ⟨Kp,hcP,hcvP,?_,?_,?_,?_⟩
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
#print axioms OutwardTopGraph.ambient_axis_linear_coordinates
#print axioms OutwardTopGraph.ambient_apex_transport
