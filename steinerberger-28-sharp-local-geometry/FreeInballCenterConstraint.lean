/- SPDX-License-Identifier: MIT -/
import FreeInballTransfer
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/- A contained ball provides an exact upper support bound on the norm
of its center. -/
omit [FiniteDimensional ℝ E] in
theorem inscribed_center_norm_le_of_support
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e:E) (he:‖e‖=1) (x:E) {r R:ℝ} (hr:0≤r)
    (hB:closedBall x r⊆C) (hR:∀ u:E, ‖u‖=1→bodySupport C u≤R) :
    r+‖x‖≤R := by
  have H := (closedBall_subset_iff_bodySupport C hc hcv hne x hr).1 hB
  by_cases hx : x=0
  · subst x
    simpa using (H e he).trans (hR e he)
  · let u := ‖x‖⁻¹•x
    have hn : 0<‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖u‖=1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have hui : ⟪u,x⟫_ℝ=‖x‖ := by
      unfold u
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    have hh := (H u hu).trans (hR u hu)
    rwa [hui] at hh

/- Upper support bound outside one tip controls the center norm once
the center has strictly negative projection along that tip. -/
omit [FiniteDimensional ℝ E] in
theorem inscribed_center_norm_le_away
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e:E) (he:‖e‖=1) (x:E) {r R ρ:ℝ} (hr:0≤r)
    (hB:closedBall x r⊆C) (hx:⟪e,x⟫_ℝ<0) (hρ:ρ≤1)
    (hR:∀ u:E, ‖u‖=1→ρ≤‖u-e‖→bodySupport C u≤R) :
    r+‖x‖≤R := by
  have H := (closedBall_subset_iff_bodySupport C hc hcv hne x hr).1 hB
  have hx0 : x≠0 := by
    intro h
    rw [h,inner_zero_right] at hx
    exact (lt_irrefl _ hx)
  let u := ‖x‖⁻¹•x
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx0
  have hu : ‖u‖=1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hui : ⟪u,x⟫_ℝ=‖x‖ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have hdot : ⟪u,e⟫_ℝ≤0 := by
    unfold u
    rw [real_inner_smul_left,real_inner_comm e x]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn.le) hx.le
  have hdist : 1≤‖u-e‖ := by
    have hq := norm_sub_sq_real u e
    rw [hu,he] at hq
    nlinarith [norm_nonneg (u-e)]
  have hh := (H u hu).trans (hR u hu (hρ.trans hdist))
  rwa [hui] at hh

/- At scale h, an inscribed ball with radius r at least the predicted
near-optimal radius yields quantitative center constraints from a
support almost-minimizing direction u near the selected tip. -/
omit [FiniteDimensional ℝ E] in
theorem inscribed_center_scaled_constraints
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e u x:E) (he:‖e‖=1) (hu:‖u‖=1) {h D η ρ r:ℝ}
    (hh:0<h) (_hD:0≤D) (_hη:0≤η) (hρ:0≤ρ)
    (hr:0≤r) (hB:closedBall x r⊆C)
    (hrLo:1-(D/2+η+D*ρ/2)*h≤r)
    (hmin:bodySupport C u≤1-(D-η)*h) (hdist:‖u-e‖≤ρ)
    (hbox:∀ v:E, ‖v‖=1→bodySupport C v≤1+h) :
    let z := h⁻¹•x
    let Z := 1+D/2+η+D*ρ/2
    ‖z‖≤Z ∧ ⟪e,z⟫_ℝ≤ -D/2+2*η+D*ρ/2+ρ*Z := by
  dsimp only
  let z := h⁻¹•x
  let Z := 1+D/2+η+D*ρ/2
  have hN := inscribed_center_norm_le_of_support C hc hcv hne e he x hr hB hbox
  have hx : x=h•z := by
    unfold z
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hnorm : ‖x‖=h*‖z‖ := by
    rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hNz : ‖z‖≤Z := by
    rw [hnorm] at hN
    apply le_of_mul_le_mul_left ?_ hh
    unfold Z
    nlinarith only [hN,hrLo]
  have H := (closedBall_subset_iff_bodySupport C hc hcv hne x hr).1 hB u hu
  rw [hx,real_inner_smul_right] at H
  have hdot : ⟪u,z⟫_ℝ≤ -D/2+2*η+D*ρ/2 := by
    apply le_of_mul_le_mul_left ?_ hh
    nlinarith only [H,hmin,hrLo]
  have hex : ⟪e,z⟫_ℝ=⟪u,z⟫_ℝ+⟪e-u,z⟫_ℝ := by rw [inner_sub_left]; ring
  have herr : ⟪e-u,z⟫_ℝ≤ρ*Z := by
    have hh' := real_inner_le_norm (e-u) z
    rw [norm_sub_rev] at hh'
    exact hh'.trans (mul_le_mul hdist hNz (norm_nonneg _) hρ)
  change ‖z‖≤Z ∧ ⟪e,z⟫_ℝ≤ -D/2+2*η+D*ρ/2+ρ*Z
  exact ⟨hNz,by rw [hex]; exact add_le_add hdot herr⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.inscribed_center_norm_le_of_support
#print axioms SharpMomentGeometry.inscribed_center_norm_le_away
#print axioms SharpMomentGeometry.inscribed_center_scaled_constraints
