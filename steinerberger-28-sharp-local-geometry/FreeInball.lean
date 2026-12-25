/- SPDX-License-Identifier: MIT -/
import BodySupportCore
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace NNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bodySupport_continuous (C : Set E) (hc : IsCompact C) (hne : C.Nonempty) :
    Continuous (bodySupport C) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:E)
  let B : ℝ≥0 := ⟨max R 0,le_max_right _ _⟩
  apply (bodySupport_lipschitz C hc hne B ?_).continuous
  intro z hz
  have h := hR hz
  rw [mem_closedBall,dist_zero_right] at h
  exact h.trans (le_max_left _ _)

/-- Signed slack of the tightest supporting hyperplane at a proposed center.
The definition is meaningful even for centers outside C. -/
def bodySupportSlack (C : Set E) (x : E) : ℝ :=
  sInf ((fun u => bodySupport C u - ⟪u,x⟫_ℝ) '' sphere (0:E) 1)

variable [FiniteDimensional ℝ E]

theorem bodySupportSlack_attains (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x : E) :
    ∃ u : E, ‖u‖=1 ∧ bodySupportSlack C x = bodySupport C u - ⟪u,x⟫_ℝ ∧
      ∀ v : E, ‖v‖=1 → bodySupportSlack C x ≤ bodySupport C v - ⟪v,x⟫_ℝ := by
  have hS : (sphere (0:E) 1).Nonempty := ⟨e₀,by simpa [mem_sphere,dist_zero_right] using he₀⟩
  have hf : Continuous (fun u : E => bodySupport C u - ⟪u,x⟫_ℝ) :=
    (bodySupport_continuous C hc hne).sub (by fun_prop)
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn hS hf.continuousOn
  have hg : IsLeast ((fun u : E => bodySupport C u - ⟪u,x⟫_ℝ) '' sphere 0 1)
      (bodySupport C u - ⟪u,x⟫_ℝ) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hmin hv
  refine ⟨u,by simpa [mem_sphere,dist_zero_right] using hu,hg.csInf_eq,?_⟩
  intro v hv
  rw [bodySupportSlack,hg.csInf_eq]
  exact hmin (by simpa [mem_sphere,dist_zero_right] using hv)

theorem bodySupportSlack_le (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x u : E) (hu : ‖u‖=1) :
    bodySupportSlack C x ≤ bodySupport C u - ⟪u,x⟫_ℝ := by
  obtain ⟨_,_,_,hs⟩ := bodySupportSlack_attains C hc hne e₀ he₀ x
  exact hs u hu

theorem bodySupportSlack_mono_bound (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x : E) (r : ℝ)
    (hr : ∀ u : E, ‖u‖=1 → r≤bodySupport C u-⟪u,x⟫_ℝ) :
    r≤bodySupportSlack C x := by
  obtain ⟨u,hu,he,_⟩ := bodySupportSlack_attains C hc hne e₀ he₀ x
  rw [he]
  exact hr u hu

theorem bodySupportSlack_sub_le (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x y : E) :
    bodySupportSlack C x-bodySupportSlack C y ≤ ‖x-y‖ := by
  obtain ⟨u,hu,hy,_⟩ := bodySupportSlack_attains C hc hne e₀ he₀ y
  have hx := bodySupportSlack_le C hc hne e₀ he₀ x u hu
  rw [hy]
  calc
    _ ≤ ⟪u,y⟫_ℝ-⟪u,x⟫_ℝ := by linarith only [hx]
    _ = ⟪u,y-x⟫_ℝ := (inner_sub_right _ _ _).symm
    _ ≤ ‖u‖*‖y-x‖ := real_inner_le_norm _ _
    _ = _ := by rw [hu,one_mul,norm_sub_rev]

theorem bodySupportSlack_lipschitz (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) :
    LipschitzWith 1 (bodySupportSlack C) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
  constructor
  · have hh := bodySupportSlack_sub_le C hc hne e₀ he₀ y x
    rw [norm_sub_rev] at hh
    linarith
  · exact bodySupportSlack_sub_le C hc hne e₀ he₀ x y

theorem closedBall_subset_iff_supportSlack (C : Set E) (hc : IsCompact C)
    (hcv : Convex ℝ C) (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1)
    (x : E) {r : ℝ} (hr : 0≤r) :
    closedBall x r⊆C ↔ r≤bodySupportSlack C x := by
  rw [closedBall_subset_iff_bodySupport C hc hcv hne x hr]
  constructor
  · intro h
    apply bodySupportSlack_mono_bound C hc hne e₀ he₀ x r
    intro u hu
    linarith [h u hu]
  · intro h u hu
    linarith [h,bodySupportSlack_le C hc hne e₀ he₀ x u hu]

/-- Supremum over nonnegative radii and all centers, no imposed bound. -/
def freeInradius (C : Set E) : ℝ := sSup {r : ℝ | 0≤r ∧ ∃ x : E, closedBall x r⊆C}

theorem freeInradius_attains (C : Set E) (hc : IsCompact C)
    (hcv : Convex ℝ C) (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) :
    ∃ x∈C, 0≤freeInradius C ∧ closedBall x (freeInradius C)⊆C ∧
      freeInradius C = bodySupportSlack C x ∧
      ∀ y∈C, bodySupportSlack C y≤freeInradius C := by
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hne
    (bodySupportSlack_lipschitz C hc hne e₀ he₀).continuous.continuousOn
  have hx0 : 0≤bodySupportSlack C x :=
    (closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ x (le_refl (0:ℝ))).1 (by
      rw [closedBall_zero]
      exact singleton_subset_iff.mpr hx)
  have hxBall := (closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ x hx0).2 le_rfl
  have hg : IsGreatest {r : ℝ | 0≤r ∧ ∃ y : E, closedBall y r⊆C}
      (bodySupportSlack C x) := by
    refine ⟨⟨hx0,x,hxBall⟩,?_⟩
    rintro r ⟨hr,y,hy⟩
    have hyC : y∈C := hy (mem_closedBall_self hr)
    exact ((closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ y hr).1 hy).trans (hmax hyC)
  have he : freeInradius C=bodySupportSlack C x := hg.csSup_eq
  exact ⟨x,hx,he.symm ▸ hx0,he.symm ▸ hxBall,he,fun y hy=>he.symm ▸ hmax hy⟩

omit [FiniteDimensional ℝ E] in
theorem symmetric_inscribed_ball_centered (C : Set E) (hcv : Convex ℝ C)
    (hsym : ∀ x∈C, -x∈C) (x : E) {r : ℝ} (_hr : 0≤r)
    (hB : closedBall x r⊆C) : closedBall (0:E) r⊆C := by
  intro y hy
  rw [mem_closedBall,dist_zero_right] at hy
  have h₁ : x+y∈C := hB (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact hy)
  have h₂ : -(x-y)∈C := hsym _ (hB (by
    rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
    exact hy))
  have hh := hcv h₁ h₂ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)+1/2=1)
  convert hh using 1
  module

omit [FiniteDimensional ℝ E] in
theorem symmetric_freeInradius_eq_centeredSup (C : Set E) (hcv : Convex ℝ C)
    (hsym : ∀ x∈C, -x∈C) :
    freeInradius C = sSup {r : ℝ | 0≤r ∧ closedBall (0:E) r⊆C} := by
  unfold freeInradius
  congr 1
  ext r
  constructor
  · rintro ⟨hr,x,hx⟩
    exact ⟨hr,symmetric_inscribed_ball_centered C hcv hsym x hr hx⟩
  · rintro ⟨hr,hB⟩
    exact ⟨hr,0,hB⟩

#print axioms bodySupportSlack_attains
#print axioms bodySupportSlack_lipschitz
#print axioms closedBall_subset_iff_supportSlack
#print axioms freeInradius_attains
#print axioms symmetric_freeInradius_eq_centeredSup
end SharpMomentGeometry
