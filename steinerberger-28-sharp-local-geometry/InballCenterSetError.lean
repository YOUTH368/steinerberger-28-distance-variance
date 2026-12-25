/- SPDX-License-Identifier: MIT -/
import InballCenterProfiles
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Geometric Hausdorff error for every feasible center of a ball whose
radius is the prescribed 1-th, including the existence of such centers.
The strict threshold t>D/2 supplies the interior reference point. -/
theorem oneTip_center_set_error (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C)
    (hne:C.Nonempty) (e:E) (he:‖e‖=1) {h D t η:ℝ}
    (hh:0<h) (hD:0≤D) (ht:D/2<t) (hr:0≤1-t*h)
    (hη:0≤η) (hηsmall:η≤t-D/2)
    (hOuter:C⊆closedBall (0:E) (1+h))
    (herr:∀ z:E,‖z‖≤t+1→|scaledInballDefect C h z-inballOneTipProfile e D z|≤η) :
    (scaledInballCenters C h t).Nonempty ∧ (inballOneTipCenters e D t).Nonempty ∧
      hausdorffDist (scaledInballCenters C h t) (inballOneTipCenters e D t)
        ≤2*(t+1)*(η/(t-D/2)) := by
  let c := (-(D/2))•e
  let R := t+1
  have hR : 0≤R := by dsimp [R]; linarith only [hD,ht]
  have hOuterSupport := outer_annulus_support_bound C hc hne hOuter
  have hCoerce := scaledInballDefect_coercive C hc hne e he hh hOuterSupport
  obtain ⟨hcn,hcf⟩ := oneTip_profile_interior e he hD
  have hcR : ‖c‖≤R := by dsimp [c,R]; linarith only [hcn,ht]
  have hFc : ∀ z:E,scaledInballDefect C h z≤t→‖z‖≤R := by
    intro z hz
    dsimp [R]
    linarith only [hCoerce z,hz]
  have hfc : ∀ z:E,inballOneTipProfile e D z≤t→‖z‖≤R := by
    intro z hz
    have hn : ‖z‖≤ inballOneTipProfile e D z := le_max_left _ _
    dsimp [R]
    linarith only [hn,hz]
  have hh' := bounded_sublevel_hausdorff_of_error (inballOneTipProfile e D)
    (scaledInballDefect C h) c ht hR hη hηsmall hcR hcf.le
    (fun z lam hlam hlam1=>oneTip_profile_mix e z c D hlam hlam1) hFc hfc herr
  rw [←scaledInballCenters_eq_sublevel C hc hcv hne e he hh hr,oneTip_sublevel_eq] at hh'
  exact hh'

/-- The symmetric counterpart is a slab intersected with a ball.
The sufficient interior-point threshold is now t>D. -/
theorem twoTip_center_set_error (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C)
    (hne:C.Nonempty) (e:E) (he:‖e‖=1) {h D t η:ℝ}
    (hh:0<h) (hD:0≤D) (ht:D<t) (hr:0≤1-t*h)
    (hη:0≤η) (hηsmall:η≤t-D)
    (hOuter:C⊆closedBall (0:E) (1+h))
    (herr:∀ z:E,‖z‖≤t+1→|scaledInballDefect C h z-inballTwoTipProfile e D z|≤η) :
    (scaledInballCenters C h t).Nonempty ∧ (inballTwoTipCenters e D t).Nonempty ∧
      hausdorffDist (scaledInballCenters C h t) (inballTwoTipCenters e D t)
        ≤2*(t+1)*(η/(t-D)) := by
  let R := t+1
  have hR : 0≤R := by dsimp [R]; linarith only [hD,ht]
  have hOuterSupport := outer_annulus_support_bound C hc hne hOuter
  have hCoerce := scaledInballDefect_coercive C hc hne e he hh hOuterSupport
  have hcf := twoTip_profile_interior e hD
  have hcR : ‖(0:E)‖≤R := by rwa [norm_zero]
  have hFc : ∀ z:E,scaledInballDefect C h z≤t→‖z‖≤R := by
    intro z hz
    dsimp [R]
    linarith only [hCoerce z,hz]
  have hfc : ∀ z:E,inballTwoTipProfile e D z≤t→‖z‖≤R := by
    intro z hz
    have hn : ‖z‖≤ inballTwoTipProfile e D z := le_max_left _ _
    dsimp [R]
    linarith only [hn,hz]
  have hh' := bounded_sublevel_hausdorff_of_error (inballTwoTipProfile e D)
    (scaledInballDefect C h) (0:E) ht hR hη hηsmall hcR hcf.le
    (fun z lam hlam hlam1=>twoTip_profile_mix e z 0 D hlam hlam1) hFc hfc herr
  rw [←scaledInballCenters_eq_sublevel C hc hcv hne e he hh hr,twoTip_sublevel_eq] at hh'
  exact hh'

#print axioms oneTip_center_set_error
#print axioms twoTip_center_set_error
end SharpMomentGeometry
