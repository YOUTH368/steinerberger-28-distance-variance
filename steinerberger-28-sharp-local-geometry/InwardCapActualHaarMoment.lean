/- SPDX-License-Identifier: MIT -/
import InwardCapProductMoment
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace Interval

namespace InwardCapMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def closedInwardCap (e : E) (h : ℝ) : Set E :=
  closedBall (0:E) 1 ∩ {x | 1-h ≤ ⟪e,x⟫_ℝ}

def openInwardCap (e : E) (h : ℝ) : Set E :=
  closedBall (0:E) 1 ∩ {x | 1-h < ⟪e,x⟫_ℝ}

/-- Orthogonal product coordinates for a unit direction, preserving actual Haar
volume and the squared norm. -/
theorem exists_cap_coordinates (e : E) (he : ‖e‖=1) :
    let L : Submodule ℝ E := ℝ ∙ e
    ∃ F : E → ℝ × Lᗮ,
      MeasurePreserving F (volume : Measure E)
        ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) ∧
      (∀ x, (F x).1 = ⟪e,x⟫_ℝ) ∧
      (∀ x, (F x).1^2+‖(F x).2‖^2 = ‖x‖^2) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  let J : E ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) := L.orthogonalDecomposition
  let G : E → L × Lᗮ := fun x => WithLp.ofLp (J x)
  have hG : MeasurePreserving G (volume : Measure E) (volume : Measure (L × Lᗮ)) :=
    (WithLp.volume_preserving_ofLp L Lᗮ).comp J.measurePreserving
  let A : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  let F : E → ℝ × Lᗮ := fun x => (A.symm (G x).1,(G x).2)
  have hG' : MeasurePreserving G (volume : Measure E)
      ((volume : Measure L).prod (volume : Measure Lᗮ)) := by
    rwa [←Measure.volume_eq_prod]
  have hP := A.symm.measurePreserving.prod (MeasurePreserving.id (volume : Measure Lᗮ))
  have hF : MeasurePreserving F (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) := hP.comp hG'
  have hdecomp (x:E) : ((G x).1:E)+((G x).2:E)=x := by
    exact J.symm_apply_apply x
  have hA (x:E) : ((F x).1 • e : E)=((G x).1:E) := by
    exact congrArg Subtype.val (A.apply_symm_apply (G x).1)
  have hdecomp' (x:E) : (F x).1 • e + ((F x).2:E) = x := by
    rw [hA]
    exact hdecomp x
  have horth (x:E) : ⟪e,((F x).2:E)⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F x).2.property
  refine ⟨F,hF,?_,?_⟩
  · intro x
    conv_rhs => rw [←hdecomp' x]
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,horth]
    ring
  · intro x
    have ho : ⟪(F x).1 • e,((F x).2:E)⟫_ℝ = 0 := by rw [real_inner_smul_left,horth,mul_zero]
    have hN := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
    rw [hdecomp',norm_smul,Real.norm_eq_abs,he,mul_one] at hN
    simp only [←pow_two, sq_abs] at hN
    exact hN.symm

/-- Exact weighted moment of a closed cap in actual ambient Haar volume. -/
theorem closed_cap_weighted_moment (e : E) (he : ‖e‖=1) {h : ℝ}
    (hh : 0 ≤ h) (hh1 : h≤1) (hd : 2 ≤ Module.finrank ℝ E) :
    let L : Submodule ℝ E := ℝ ∙ e
    (∫ x : E in closedInwardCap e h, 1-‖x‖^2) =
      (2/((Module.finrank ℝ E:ℝ)+1))*
      (volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1) *
      (∫ s : ℝ in (1-h)..1, (1-s^2)^(((Module.finrank ℝ E:ℝ)+1)/2)) := by
  dsimp only
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨F,hF,hax,hN⟩ := exists_cap_coordinates e he
  change MeasurePreserving F (volume : Measure E)
      ((volume : Measure ℝ).prod (volume : Measure Lᗮ)) at hF
  let T := productCap (E:=Lᗮ) h
  have hpre : F ⁻¹' T = closedInwardCap e h := by
    ext x
    change ((F x).1 ∈ Icc (1-h) 1 ∧ (F x).1^2+‖(F x).2‖^2≤1) ↔
      (x∈closedBall (0:E) 1 ∧ 1-h≤⟪e,x⟫_ℝ)
    rw [hN,hax,mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨by nlinarith [norm_nonneg x],ha.1⟩
    · rintro ⟨hn,ha⟩
      have hc : ⟪e,x⟫_ℝ≤1 := by
        calc
          _ ≤ ‖e‖*‖x‖ := real_inner_le_norm _ _
          _ ≤ 1 := by simpa [he] using hn
      exact ⟨⟨ha,hc⟩,pow_le_pow_left₀ (norm_nonneg x) hn 2 |>.trans (by norm_num)⟩
  let f : ℝ × Lᗮ → ℝ := fun z => 1-z.1^2-‖z.2‖^2
  have hf : AEStronglyMeasurable f ((volume : Measure E).map F) := by
    apply Continuous.aestronglyMeasurable
    unfold f
    fun_prop
  have hmap := setIntegral_map (μ:=(volume : Measure E)) (measurableSet_productCap h) hf
      hF.measurable.aemeasurable
  rw [hF.map_eq,hpre] at hmap
  have hfun (x:E) : f (F x) = 1-‖x‖^2 := by
    unfold f
    linarith [hN x]
  simp_rw [hfun] at hmap
  rw [← hmap]
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : Module.finrank ℝ Lᗮ = Module.finrank ℝ E-1 := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have hm : 0 < Module.finrank ℝ Lᗮ := by omega
  have hM := product_cap_weighted_moment (E:=Lᗮ) hh hh1 hm
  change (∫ x in T, f x ∂((volume : Measure ℝ).prod (volume : Measure Lᗮ))) = _
  rw [hM]
  have hadd : Module.finrank ℝ Lᗮ + 1 = Module.finrank ℝ E := by omega
  have hcast' : (Module.finrank ℝ Lᗮ:ℝ)+1=(Module.finrank ℝ E:ℝ) := by exact_mod_cast hadd
  have hcast : ((Module.finrank ℝ Lᗮ:ℕ):ℝ)+2=(Module.finrank ℝ E:ℝ)+1 := by
    linarith
  rw [hcast]

/-- The axial cutting hyperplane has zero ambient Haar measure. -/
theorem axial_plane_null (e : E) (he : ‖e‖=1) (s : ℝ) :
    (volume : Measure E) {x | ⟪e,x⟫_ℝ=s} = 0 := by
  let L : Submodule ℝ E := ℝ ∙ e
  obtain ⟨F,hF,hax,_⟩ := exists_cap_coordinates e he
  let T : Set (ℝ × Lᗮ) := ({s}:Set ℝ) ×ˢ univ
  have hT : MeasurableSet T := (measurableSet_singleton s).prod MeasurableSet.univ
  have hpre : F ⁻¹' T = {x | ⟪e,x⟫_ℝ=s} := by
    ext x
    change ((F x).1∈({s}:Set ℝ) ∧ (F x).2 ∈ (univ:Set Lᗮ)) ↔ _
    rw [hax]
    simp
  rw [←hpre, ← Measure.map_apply hF.measurable hT, hF.map_eq]
  unfold T
  rw [Measure.prod_prod, measure_singleton, zero_mul]

/-- The open cut differs from the closed cap only by a Haar-null face. -/
theorem inward_caps_ae_eq (e : E) (he : ‖e‖=1) (h : ℝ) :
    closedInwardCap e h =ᵐ[(volume : Measure E)] openInwardCap e h := by
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null (μ:=(volume : Measure E)) _ (axial_plane_null e he (1-h))
    intro x hx
    have hx1 := hx.1.2
    have hxB := hx.1.1
    have hle : ⟪e,x⟫_ℝ≤1-h := by
      by_contra! hlt
      exact hx.2 ⟨hxB,hlt⟩
    exact le_antisymm hle hx1
  · have hs : openInwardCap e h ⊆ closedInwardCap e h := by
      intro x hx
      exact ⟨hx.1, le_of_lt (show 1-h<⟪e,x⟫_ℝ from hx.2)⟩
    rw [sdiff_eq_empty.mpr hs, measure_empty]

/-- Exact weighted moment of the open cap, suitable for separating a convex
competitor contained in the complementary closed half-space. -/
theorem open_cap_weighted_moment (e : E) (he : ‖e‖=1) {h : ℝ}
    (hh : 0 ≤ h) (hh1 : h≤1) (hd : 2 ≤ Module.finrank ℝ E) :
    let L : Submodule ℝ E := ℝ ∙ e
    (∫ x : E in openInwardCap e h, 1-‖x‖^2) =
      (2/((Module.finrank ℝ E:ℝ)+1))*
      (volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1) *
      (∫ s : ℝ in (1-h)..1, (1-s^2)^(((Module.finrank ℝ E:ℝ)+1)/2)) := by
  dsimp only
  rw [← Measure.restrict_congr_set (inward_caps_ae_eq e he h)]
  exact closed_cap_weighted_moment e he hh hh1 hd

end InwardCapMoment

#print axioms InwardCapMoment.exists_cap_coordinates
#print axioms InwardCapMoment.closed_cap_weighted_moment

#print axioms InwardCapMoment.axial_plane_null
#print axioms InwardCapMoment.inward_caps_ae_eq
#print axioms InwardCapMoment.open_cap_weighted_moment
