/- SPDX-License-Identifier: MIT -/
import OuterSupportCore
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem bodySupport_sub_le_hausdorff (C T : Set E) (hc:IsCompact C) (ht:IsCompact T)
    (hne:C.Nonempty) (htne:T.Nonempty) (u:E) (hu:‖u‖=1) :
    bodySupport C u-bodySupport T u≤hausdorffDist C T := by
  obtain ⟨x,hx,hEq,_⟩ := bodySupport_attains C hc hne u
  obtain ⟨y,hy,heq⟩ := ht.exists_infDist_eq_dist htne x
  have hδ := infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hne htne hc.isBounded ht.isBounded)
  have hi := real_inner_le_norm u (x-y)
  rw [hu,one_mul,inner_sub_right,←dist_eq_norm,←heq] at hi
  have hSup := le_bodySupport T ht htne u hy
  linarith

omit [FiniteDimensional ℝ E] in
theorem hausdorffDist_le_of_support_bounds (C T : Set E) (hc:IsCompact C) (ht:IsCompact T)
    (hcv:Convex ℝ C) (htv:Convex ℝ T) (hne:C.Nonempty) (htne:T.Nonempty)
    {r:ℝ} (hr:0≤r)
    (hCT:∀ u:E,‖u‖=1 → bodySupport C u-bodySupport T u≤r)
    (hTC:∀ u:E,‖u‖=1 → bodySupport T u-bodySupport C u≤r) :
    hausdorffDist C T≤r := by
  apply hausdorffDist_le_of_infDist hr
  · intro x hx
    by_contra! hb
    obtain ⟨u,hu,hcut⟩ := projection_support_inner_deficit T ht htv htne x (hr.trans_lt hb)
    have hT := bodySupport_le_of_forall T ht htne u _ hcut
    have hC := le_bodySupport C hc hne u hx
    linarith [hCT u hu]
  · intro x hx
    by_contra! hb
    obtain ⟨u,hu,hcut⟩ := projection_support_inner_deficit C hc hcv hne x (hr.trans_lt hb)
    have hC := bodySupport_le_of_forall C hc hne u _ hcut
    have hT := le_bodySupport T ht htne u hx
    linarith [hTC u hu]

theorem closedBall_one_support (x u:E) (hu:‖u‖=1) :
    bodySupport (closedBall x 1) u=1+⟪u,x⟫_ℝ := by
  have hc : IsCompact (closedBall x (1:ℝ)) := isCompact_closedBall _ _
  have hne : (closedBall x 1).Nonempty := ⟨x,mem_closedBall_self zero_le_one⟩
  apply le_antisymm
  · apply bodySupport_le_of_forall _ hc hne
    intro y hy
    have hi := real_inner_le_norm u (y-x)
    rw [hu,one_mul,inner_sub_right] at hi
    have hy' : ‖y-x‖≤1 := by simpa [mem_closedBall,dist_eq_norm] using hy
    linarith
  · have hin : x+u∈closedBall x 1 := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,hu]
    have h := le_bodySupport _ hc hne u hin
    rw [inner_add_right,real_inner_self_eq_norm_sq,hu,one_pow] at h
    linarith

theorem hausdorffDist_closedBall_eq_support_extrema
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e:E) (he:‖e‖=1) (x:E) :
    hausdorffDist C (closedBall x 1)=
      max (bodyOuterSupport C x-1) (1-bodySupportSlack C x) := by
  let T := closedBall x 1
  have ht : IsCompact T := isCompact_closedBall _ _
  have htne : T.Nonempty := ⟨x,mem_closedBall_self zero_le_one⟩
  have htv : Convex ℝ T := convex_closedBall _ _
  let r := max (bodyOuterSupport C x-1) (1-bodySupportSlack C x)
  have hSpan : bodySupportSlack C x≤bodyOuterSupport C x :=
    (bodySupportSlack_le C hc hne e he x e he).trans (bodyOuterSupport_ge C hc hne e he x e he)
  have hr : 0≤r := by
    have h1 : bodyOuterSupport C x-1≤r := le_max_left _ _
    have h2 : 1-bodySupportSlack C x≤r := le_max_right _ _
    linarith
  apply le_antisymm
  · apply hausdorffDist_le_of_support_bounds C T hc ht hcv htv hne htne hr
    · intro u hu
      change bodySupport C u-bodySupport (closedBall x 1) u≤r
      rw [closedBall_one_support x u hu]
      have h := bodyOuterSupport_ge C hc hne e he x u hu
      have hr' : bodyOuterSupport C x-1≤r := le_max_left _ _
      linarith
    · intro u hu
      change bodySupport (closedBall x 1) u-bodySupport C u≤r
      rw [closedBall_one_support x u hu]
      have h := bodySupportSlack_le C hc hne e he x u hu
      have hr' : 1-bodySupportSlack C x≤r := le_max_right _ _
      linarith
  · apply max_le
    · obtain ⟨u,hu,hEq,_⟩ := bodyOuterSupport_attains C hc hne e he x
      have h := bodySupport_sub_le_hausdorff C T hc ht hne htne u hu
      change bodySupport C u-bodySupport (closedBall x 1) u≤_ at h
      rw [closedBall_one_support x u hu] at h
      linarith
    · obtain ⟨u,hu,hEq,_⟩ := bodySupportSlack_attains C hc hne e he x
      have h := bodySupport_sub_le_hausdorff T C ht hc htne hne u hu
      change bodySupport (closedBall x 1) u-bodySupport C u≤_ at h
      rw [closedBall_one_support x u hu,hausdorffDist_comm (s:=T) (t:=C)] at h
      linarith

#print axioms bodySupport_sub_le_hausdorff
#print axioms hausdorffDist_closedBall_eq_support_extrema
end SharpMomentGeometry
