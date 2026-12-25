/- SPDX-License-Identifier: MIT -/
import RadiusSupportExtrema
import TranslatedBallMinimaxCore
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Infimum over all centers and all nonnegative ball radii. -/
def bestFreeRadiusHausdorff (C:Set E) : ℝ :=
  sInf {v:ℝ | ∃ x:E, ∃ r:ℝ, 0≤r ∧ v=hausdorffDist C (closedBall x r)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bestFreeRadiusHausdorff_le (C:Set E) (x:E) {r:ℝ} (hr:0≤r) :
    bestFreeRadiusHausdorff C≤hausdorffDist C (closedBall x r) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨_,_,_,rfl⟩; exact hausdorffDist_nonneg⟩
  · exact ⟨x,r,hr,rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem le_bestFreeRadiusHausdorff (C:Set E) (q:ℝ)
    (hq:∀ x:E,∀ r:ℝ,0≤r→q≤hausdorffDist C (closedBall x r)) :
    q≤bestFreeRadiusHausdorff C := by
  apply le_csInf
  · exact ⟨_,0,0,le_rfl,rfl⟩
  · rintro _ ⟨x,r,hr,rfl⟩
    exact hq x r hr

/-- Radius changes cannot conceal a translation: the center displacement
is bounded by the sum of the errors against a fixed centered unit ball. -/
theorem center_norm_le_sum_free_radius_hausdorff (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (x:E) {r:ℝ} (hr:0≤r) :
    ‖x‖≤hausdorffDist C (closedBall x r)+hausdorffDist C (closedBall (0:E) 1) := by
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
    let A := closedBall x r
    let B := closedBall (0:E) 1
    have hA : IsCompact A := isCompact_closedBall _ _
    have hB : IsCompact B := isCompact_closedBall _ _
    have hAne : A.Nonempty := ⟨x,mem_closedBall_self hr⟩
    have hBne : B.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
    have h₁ := bodySupport_sub_le_hausdorff A C hA hc hAne hne u hu
    have h₂ := bodySupport_sub_le_hausdorff C B hc hB hne hBne u hu
    have h₃ := bodySupport_sub_le_hausdorff C A hc hA hne hAne (-u) (by simpa using hu)
    have h₄ := bodySupport_sub_le_hausdorff B C hB hc hBne hne (-u) (by simpa using hu)
    change bodySupport (closedBall x r) u-bodySupport C u≤_ at h₁
    change bodySupport C u-bodySupport (closedBall (0:E) 1) u≤_ at h₂
    change bodySupport C (-u)-bodySupport (closedBall x r) (-u)≤_ at h₃
    change bodySupport (closedBall (0:E) 1) (-u)-bodySupport C (-u)≤_ at h₄
    rw [closedBall_radius_support x u hu hr,hux,hausdorffDist_comm (s:=A) (t:=C)] at h₁
    rw [closedBall_one_support (0:E) u hu,inner_zero_right,add_zero] at h₂
    rw [closedBall_radius_support x (-u) (by simpa using hu) hr,inner_neg_left,hux] at h₃
    rw [closedBall_one_support (0:E) (-u) (by simpa using hu),inner_zero_right,add_zero,
      hausdorffDist_comm (s:=B) (t:=C)] at h₄
    linarith only [h₁,h₂,h₃,h₄]

/- The radius-flexible one-tip profile has the same minimum as its
fixed-radius counterpart, and the two-tip profile improves to that minimum. -/
omit [FiniteDimensional ℝ E] in
theorem oneTip_free_radius_lower (e z:E) (D t:ℝ) :
    (1+D)/2≤max (max ‖z‖ (1-⟪e,z⟫_ℝ)-t) (max ‖z‖ (D+⟪e,z⟫_ℝ)+t) := by
  have h1 := le_max_right ‖z‖ (1-⟪e,z⟫_ℝ)
  have h2 := le_max_right ‖z‖ (D+⟪e,z⟫_ℝ)
  have h3 := le_max_left (max ‖z‖ (1-⟪e,z⟫_ℝ)-t) (max ‖z‖ (D+⟪e,z⟫_ℝ)+t)
  have h4 := le_max_right (max ‖z‖ (1-⟪e,z⟫_ℝ)-t) (max ‖z‖ (D+⟪e,z⟫_ℝ)+t)
  linarith

omit [FiniteDimensional ℝ E] in
theorem twoTip_free_radius_lower (e z:E) (D t:ℝ) :
    (1+D)/2≤max (max ‖z‖ (1+|⟪e,z⟫_ℝ|)-t) (max ‖z‖ (D+|⟪e,z⟫_ℝ|)+t) := by
  have h1 := le_max_right ‖z‖ (1+|⟪e,z⟫_ℝ|)
  have h2 := le_max_right ‖z‖ (D+|⟪e,z⟫_ℝ|)
  have h3 := le_max_left (max ‖z‖ (1+|⟪e,z⟫_ℝ|)-t) (max ‖z‖ (D+|⟪e,z⟫_ℝ|)+t)
  have h4 := le_max_right (max ‖z‖ (1+|⟪e,z⟫_ℝ|)-t) (max ‖z‖ (D+|⟪e,z⟫_ℝ|)+t)
  linarith [abs_nonneg (⟪e,z⟫_ℝ)]

omit [FiniteDimensional ℝ E] in
theorem twoTip_free_radius_attains (e:E) (D:ℝ) (hD:0≤D) :
    max (max ‖(0:E)‖ (1+|⟪e,(0:E)⟫_ℝ|)-(1-D)/2)
        (max ‖(0:E)‖ (D+|⟪e,(0:E)⟫_ℝ|)+(1-D)/2)=(1+D)/2 := by
  simp only [norm_zero,inner_zero_right,abs_zero,add_zero,max_eq_right zero_le_one,max_eq_right hD]
  rw [max_eq_left (by linarith : D+(1-D)/2≤1-(1-D)/2)]
  ring

#print axioms center_norm_le_sum_free_radius_hausdorff
#print axioms oneTip_free_radius_lower
#print axioms twoTip_free_radius_lower
#print axioms twoTip_free_radius_attains
end SharpMomentGeometry
