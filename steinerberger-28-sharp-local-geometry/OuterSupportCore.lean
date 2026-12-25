/- SPDX-License-Identifier: MIT -/
import FreeInball
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximal shifted support in a unit direction, the circumball radius
about a specified center. -/
def bodyOuterSupport (C : Set E) (x : E) : ℝ :=
  sSup ((fun u => bodySupport C u - ⟪u,x⟫_ℝ) '' sphere (0:E) 1)

variable [FiniteDimensional ℝ E]
theorem bodyOuterSupport_attains (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x : E) :
    ∃ u : E, ‖u‖=1 ∧ bodyOuterSupport C x = bodySupport C u - ⟪u,x⟫_ℝ ∧
      ∀ v : E, ‖v‖=1 → bodySupport C v - ⟪v,x⟫_ℝ ≤ bodyOuterSupport C x := by
  have hS : (sphere (0:E) 1).Nonempty := ⟨e₀,by simpa [mem_sphere,dist_zero_right] using he₀⟩
  have hf : Continuous (fun u : E => bodySupport C u - ⟪u,x⟫_ℝ) :=
    (bodySupport_continuous C hc hne).sub (by fun_prop)
  obtain ⟨u,hu,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hS hf.continuousOn
  have hg : IsGreatest ((fun u : E => bodySupport C u - ⟪u,x⟫_ℝ) '' sphere 0 1)
      (bodySupport C u - ⟪u,x⟫_ℝ) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hmax hv
  refine ⟨u,by simpa [mem_sphere,dist_zero_right] using hu,hg.csSup_eq,?_⟩
  intro v hv
  rw [bodyOuterSupport,hg.csSup_eq]
  exact hmax (by simpa [mem_sphere,dist_zero_right] using hv)

theorem bodyOuterSupport_ge (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x u : E) (hu : ‖u‖=1) :
    bodySupport C u - ⟪u,x⟫_ℝ ≤ bodyOuterSupport C x := by
  obtain ⟨_,_,_,hs⟩ := bodyOuterSupport_attains C hc hne e₀ he₀ x
  exact hs u hu

theorem bodyOuterSupport_mono_bound (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x : E) (r : ℝ)
    (hr : ∀ u : E, ‖u‖=1 → bodySupport C u-⟪u,x⟫_ℝ≤r) :
    bodyOuterSupport C x≤r := by
  obtain ⟨u,hu,he,_⟩ := bodyOuterSupport_attains C hc hne e₀ he₀ x
  rw [he]
  exact hr u hu

theorem body_subset_closedBall_iff_outerSupport (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) (x : E) {r : ℝ} (hr : 0≤r) :
    C ⊆ closedBall x r ↔ bodyOuterSupport C x≤r := by
  constructor
  · intro h
    apply bodyOuterSupport_mono_bound C hc hne e₀ he₀ x r
    intro u hu
    obtain ⟨z,hz,hEq,_⟩ := bodySupport_attains C hc hne u
    rw [hEq,←inner_sub_right]
    have hi := real_inner_le_norm u (z-x)
    rw [hu,one_mul] at hi
    exact hi.trans (by simpa [mem_closedBall,dist_eq_norm] using h hz)
  · intro h z hz
    rw [mem_closedBall,dist_eq_norm]
    by_contra! hbad
    have hv : 0<‖z-x‖ := hr.trans_lt hbad
    let u : E := ‖z-x‖⁻¹ • (z-x)
    have hu : ‖u‖=1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hv.le),inv_mul_cancel₀ hv.ne']
    have hi : ⟪u,z-x⟫_ℝ=‖z-x‖ := by
      unfold u
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have hb := (le_bodySupport C hc hne u hz)
    have hsup := (bodyOuterSupport_ge C hc hne e₀ he₀ x u hu).trans h
    rw [inner_sub_right] at hi
    linarith

#print axioms bodyOuterSupport_attains
#print axioms body_subset_closedBall_iff_outerSupport
end SharpMomentGeometry
