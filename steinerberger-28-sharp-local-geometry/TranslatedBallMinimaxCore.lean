/- SPDX-License-Identifier: MIT -/
import HausdorffSupportShift
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Infimum over every center; the radius is fixed at one. -/
def bestTranslatedUnitBallHausdorff (C:Set E) : ℝ :=
  sInf (range fun x:E=>hausdorffDist C (closedBall x 1))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bestTranslatedUnitBallHausdorff_le (C:Set E) (x:E) :
    bestTranslatedUnitBallHausdorff C≤hausdorffDist C (closedBall x 1) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨_,rfl⟩; exact hausdorffDist_nonneg⟩
  · exact mem_range_self x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem le_bestTranslatedUnitBallHausdorff (C:Set E) (r:ℝ)
    (hr:∀ x:E,r≤hausdorffDist C (closedBall x 1)) :
    r≤bestTranslatedUnitBallHausdorff C := by
  apply le_csInf
  · exact ⟨_,mem_range_self (0:E)⟩
  · rintro _ ⟨x,rfl⟩
    exact hr x

/-- The displacement of translated unit ball centers is bounded by
the sum of their Hausdorff errors against the same compact body. -/
theorem center_norm_le_sum_hausdorff (C:Set E) (hc:IsCompact C) (hne:C.Nonempty) (x:E) :
    ‖x‖≤hausdorffDist C (closedBall x 1)+hausdorffDist C (closedBall (0:E) 1) := by
  by_cases hx:x=0
  · subst x
    simp only [norm_zero]
    exact add_nonneg hausdorffDist_nonneg hausdorffDist_nonneg
  · have hxpos := norm_pos_iff.mpr hx
    let u := ‖x‖⁻¹•x
    have hu : ‖u‖=1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxpos.le),inv_mul_cancel₀ hxpos.ne']
    have hux : ⟪u,x⟫_ℝ=‖x‖ := by
      unfold u
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have hp := bodySupport_sub_le_hausdorff (closedBall x 1) C
      (isCompact_closedBall _ _) hc ⟨_,mem_closedBall_self zero_le_one⟩ hne u hu
    have hq := bodySupport_sub_le_hausdorff C (closedBall (0:E) 1) hc
      (isCompact_closedBall _ _) hne ⟨_,mem_closedBall_self zero_le_one⟩ u hu
    rw [closedBall_one_support x u hu,hux,hausdorffDist_comm (s:=closedBall x 1) (t:=C)] at hp
    rw [closedBall_one_support (0:E) u hu,inner_zero_right,add_zero] at hq
    linarith

/- Algebraic minimax value and an explicit attaining center. There is
no claim that this leading-order minimizer is unique. -/
omit [FiniteDimensional ℝ E] in
theorem translated_profile_minimum (e z:E) (he:‖e‖=1) {D:ℝ} (hD:0≤D) (hD1:D≤1) :
    (1+D)/2≤max (max ‖z‖ (1-⟪e,z⟫_ℝ)) (max ‖z‖ (D+⟪e,z⟫_ℝ)) ∧
    let z₀ := ((1-D)/2)•e
    ‖z₀‖≤1 ∧ max (max ‖z₀‖ (1-⟪e,z₀⟫_ℝ)) (max ‖z₀‖ (D+⟪e,z₀⟫_ℝ))=(1+D)/2 := by
  constructor
  · have h1 := (le_max_right ‖z‖ (1-⟪e,z⟫_ℝ)).trans
      (le_max_left (max ‖z‖ (1-⟪e,z⟫_ℝ)) (max ‖z‖ (D+⟪e,z⟫_ℝ)))
    have h2 := (le_max_right ‖z‖ (D+⟪e,z⟫_ℝ)).trans
      (le_max_right (max ‖z‖ (1-⟪e,z⟫_ℝ)) (max ‖z‖ (D+⟪e,z⟫_ℝ)))
    linarith
  · dsimp only
    have hnorm : ‖((1-D)/2)•e‖=(1-D)/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),he,mul_one]
    have hi : ⟪e,((1-D)/2)•e⟫_ℝ=(1-D)/2 := by
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
    rw [hnorm,hi]
    refine ⟨by linarith,?_⟩
    rw [max_eq_right (by linarith : (1-D)/2≤1-(1-D)/2),
        max_eq_right (by linarith : (1-D)/2≤D+(1-D)/2),
        max_eq_left (by linarith : D+(1-D)/2≤1-(1-D)/2)]
    ring

theorem symmetric_bestTranslatedUnitBallHausdorff_eq_centered
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (hsym:∀ x∈C,-x∈C) :
    bestTranslatedUnitBallHausdorff C=hausdorffDist C (closedBall (0:E) 1) := by
  have hEven (u:E) : bodySupport C (-u)=bodySupport C u := by
    apply le_antisymm
    · apply bodySupport_le_of_forall C hc hne
      intro y hy
      have h := le_bodySupport C hc hne u (hsym y hy)
      simpa only [inner_neg_left,inner_neg_right] using h
    · apply bodySupport_le_of_forall C hc hne
      intro y hy
      have h := le_bodySupport C hc hne (-u) (hsym y hy)
      simpa only [inner_neg_left,inner_neg_right,neg_neg] using h
  apply le_antisymm (bestTranslatedUnitBallHausdorff_le C 0)
  apply le_bestTranslatedUnitBallHausdorff
  intro x
  let T := closedBall (0:E) 1
  let B := closedBall x 1
  have ht : IsCompact T := isCompact_closedBall _ _
  have hb : IsCompact B := isCompact_closedBall _ _
  have htne : T.Nonempty := ⟨_,mem_closedBall_self zero_le_one⟩
  have hbne : B.Nonempty := ⟨_,mem_closedBall_self zero_le_one⟩
  apply hausdorffDist_le_of_support_bounds C T hc ht hcv (convex_closedBall _ _) hne htne hausdorffDist_nonneg
  · intro u hu
    have ha := bodySupport_sub_le_hausdorff C B hc hb hne hbne u hu
    have hd := bodySupport_sub_le_hausdorff C B hc hb hne hbne (-u) (by simpa using hu)
    change bodySupport C u-bodySupport (closedBall x 1) u≤_ at ha
    change bodySupport C (-u)-bodySupport (closedBall x 1) (-u)≤_ at hd
    rw [closedBall_one_support x u hu] at ha
    rw [hEven,closedBall_one_support x (-u) (by simpa using hu),inner_neg_left] at hd
    change bodySupport C u-bodySupport (closedBall (0:E) 1) u≤_
    rw [closedBall_one_support 0 u hu,inner_zero_right,add_zero]
    linarith
  · intro u hu
    have ha := bodySupport_sub_le_hausdorff B C hb hc hbne hne u hu
    have hd := bodySupport_sub_le_hausdorff B C hb hc hbne hne (-u) (by simpa using hu)
    change bodySupport (closedBall x 1) u-bodySupport C u≤_ at ha
    change bodySupport (closedBall x 1) (-u)-bodySupport C (-u)≤_ at hd
    rw [closedBall_one_support x u hu, hausdorffDist_comm (s:=B) (t:=C)] at ha
    rw [hEven,closedBall_one_support x (-u) (by simpa using hu),inner_neg_left,hausdorffDist_comm (s:=B) (t:=C)] at hd
    change bodySupport (closedBall (0:E) 1) u-bodySupport C u≤_
    rw [closedBall_one_support 0 u hu,inner_zero_right,add_zero]
    linarith

#print axioms center_norm_le_sum_hausdorff
#print axioms translated_profile_minimum
#print axioms symmetric_bestTranslatedUnitBallHausdorff_eq_centered
end SharpMomentGeometry
