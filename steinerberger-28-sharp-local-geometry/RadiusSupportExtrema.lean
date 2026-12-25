/- SPDX-License-Identifier: MIT -/
import HausdorffSupportShift
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem closedBall_radius_support (x u:E) (hu:‖u‖=1) {r:ℝ} (hr:0≤r) :
    bodySupport (closedBall x r) u=r+⟪u,x⟫_ℝ := by
  have hc : IsCompact (closedBall x r) := isCompact_closedBall _ _
  have hne : (closedBall x r).Nonempty := ⟨x,mem_closedBall_self hr⟩
  apply le_antisymm
  · apply bodySupport_le_of_forall _ hc hne
    intro y hy
    have hi := real_inner_le_norm u (y-x)
    rw [hu,one_mul,inner_sub_right] at hi
    have hy' : ‖y-x‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hy
    linarith
  · have hin : x+r•u∈closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,hu,mul_one]
    have h := le_bodySupport _ hc hne u hin
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at h
    linarith

theorem hausdorffDist_closedBall_radius_eq_support_extrema
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e:E) (he:‖e‖=1) (x:E) {r:ℝ} (hr:0≤r) :
    hausdorffDist C (closedBall x r)=
      max (bodyOuterSupport C x-r) (r-bodySupportSlack C x) := by
  let T := closedBall x r
  have ht : IsCompact T := isCompact_closedBall _ _
  have htne : T.Nonempty := ⟨x,mem_closedBall_self hr⟩
  have htv : Convex ℝ T := convex_closedBall _ _
  let q := max (bodyOuterSupport C x-r) (r-bodySupportSlack C x)
  have hSpan : bodySupportSlack C x≤bodyOuterSupport C x :=
    (bodySupportSlack_le C hc hne e he x e he).trans (bodyOuterSupport_ge C hc hne e he x e he)
  have hq : 0≤q := by
    have h1 : bodyOuterSupport C x-r≤q := le_max_left _ _
    have h2 : r-bodySupportSlack C x≤q := le_max_right _ _
    linarith
  apply le_antisymm
  · apply hausdorffDist_le_of_support_bounds C T hc ht hcv htv hne htne hq
    · intro u hu
      change bodySupport C u-bodySupport (closedBall x r) u≤q
      rw [closedBall_radius_support x u hu hr]
      have h := bodyOuterSupport_ge C hc hne e he x u hu
      have hr' : bodyOuterSupport C x-r≤q := le_max_left _ _
      linarith
    · intro u hu
      change bodySupport (closedBall x r) u-bodySupport C u≤q
      rw [closedBall_radius_support x u hu hr]
      have h := bodySupportSlack_le C hc hne e he x u hu
      have hr' : r-bodySupportSlack C x≤q := le_max_right _ _
      linarith
  · apply max_le
    · obtain ⟨u,hu,hEq,_⟩ := bodyOuterSupport_attains C hc hne e he x
      have h := bodySupport_sub_le_hausdorff C T hc ht hne htne u hu
      change bodySupport C u-bodySupport (closedBall x r) u≤_ at h
      rw [closedBall_radius_support x u hu hr] at h
      linarith
    · obtain ⟨u,hu,hEq,_⟩ := bodySupportSlack_attains C hc hne e he x
      have h := bodySupport_sub_le_hausdorff T C ht hc htne hne u hu
      change bodySupport (closedBall x r) u-bodySupport C u≤_ at h
      rw [closedBall_radius_support x u hu hr,hausdorffDist_comm (s:=T) (t:=C)] at h
      linarith

#print axioms closedBall_radius_support
#print axioms hausdorffDist_closedBall_radius_eq_support_extrema
end SharpMomentGeometry
