/- SPDX-License-Identifier: MIT -/
import FreeInball
import CenterSublevelStability
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-tip and antipodal two-tip limiting objective functions. -/
def inballOneTipProfile (e:E) (D:ℝ) (z:E) : ℝ :=
  max ‖z‖ (D+⟪e,z⟫_ℝ)
def inballTwoTipProfile (e:E) (D:ℝ) (z:E) : ℝ :=
  max ‖z‖ (D+|⟪e,z⟫_ℝ|)

/-- The corresponding scalar-threshold limiting geometric center regions. -/
def inballOneTipCenters (e:E) (D t:ℝ) : Set E :=
  {z:E | ‖z‖≤t ∧ ⟪e,z⟫_ℝ≤t-D}
def inballTwoTipCenters (e:E) (D t:ℝ) : Set E :=
  {z:E | ‖z‖≤t ∧ |⟪e,z⟫_ℝ|≤t-D}

theorem oneTip_sublevel_eq (e:E) (D t:ℝ) :
    {z:E | inballOneTipProfile e D z≤t}=inballOneTipCenters e D t := by
  ext z
  change max ‖z‖ (D+⟪e,z⟫_ℝ)≤t ↔ ‖z‖≤t ∧ ⟪e,z⟫_ℝ≤t-D
  rw [max_le_iff]
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by linarith⟩

theorem twoTip_sublevel_eq (e:E) (D t:ℝ) :
    {z:E | inballTwoTipProfile e D z≤t}=inballTwoTipCenters e D t := by
  ext z
  change max ‖z‖ (D+|⟪e,z⟫_ℝ|)≤t ↔ ‖z‖≤t ∧ |⟪e,z⟫_ℝ|≤t-D
  rw [max_le_iff]
  constructor
  · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by linarith⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨h₁,by linarith⟩

theorem profile_mix_norm_le (x c:E) {lam:ℝ} (hlam:0≤lam) (hlam1:lam≤1) :
    ‖(1-lam)•x+lam•c‖≤(1-lam)*‖x‖+lam*‖c‖ := by
  calc
    _ ≤ ‖(1-lam)•x‖+‖lam•c‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hlam1),abs_of_nonneg hlam]

theorem oneTip_profile_mix (e x c:E) (D:ℝ) {lam:ℝ} (hlam:0≤lam) (hlam1:lam≤1) :
    inballOneTipProfile e D ((1-lam)•x+lam•c)≤
      (1-lam)*inballOneTipProfile e D x+lam*inballOneTipProfile e D c := by
  unfold inballOneTipProfile
  apply max_le
  · exact (profile_mix_norm_le x c hlam hlam1).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hlam1))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam))
  · have heq : D+⟪e,(1-lam)•x+lam•c⟫_ℝ =
        (1-lam)*(D+⟪e,x⟫_ℝ)+lam*(D+⟪e,c⟫_ℝ) := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      ring
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hlam1))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam)

theorem twoTip_profile_mix (e x c:E) (D:ℝ) {lam:ℝ} (hlam:0≤lam) (hlam1:lam≤1) :
    inballTwoTipProfile e D ((1-lam)•x+lam•c)≤
      (1-lam)*inballTwoTipProfile e D x+lam*inballTwoTipProfile e D c := by
  unfold inballTwoTipProfile
  apply max_le
  · exact (profile_mix_norm_le x c hlam hlam1).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hlam1))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam))
  · have hh : |⟪e,(1-lam)•x+lam•c⟫_ℝ|≤(1-lam)*|⟪e,x⟫_ℝ|+lam*|⟪e,c⟫_ℝ| := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      calc
        _ ≤ |(1-lam)*⟪e,x⟫_ℝ|+|lam*⟪e,c⟫_ℝ| := abs_add_le _ _
        _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlam1),abs_of_nonneg hlam]
    have hh' : D+|⟪e,(1-lam)•x+lam•c⟫_ℝ|≤
        (1-lam)*(D+|⟪e,x⟫_ℝ|)+lam*(D+|⟪e,c⟫_ℝ|) := by linarith only [hh]
    exact hh'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hlam1))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam))

theorem oneTip_profile_interior (e:E) (he:‖e‖=1) {D:ℝ} (hD:0≤D) :
    ‖(-(D/2))•e‖=D/2 ∧ inballOneTipProfile e D ((-(D/2))•e)=D/2 := by
  have hn : ‖(-(D/2))•e‖=D/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (div_nonneg hD (by norm_num) : 0≤D/2),he,mul_one]
  refine ⟨hn,?_⟩
  unfold inballOneTipProfile
  rw [hn,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
  have hEq : D+ -(D/2)*1^2=D/2 := by ring
  rw [hEq,max_self]

theorem twoTip_profile_interior (e:E) {D:ℝ} (hD:0≤D) :
    inballTwoTipProfile e D 0=D := by
  unfold inballTwoTipProfile
  rw [norm_zero,inner_zero_right,abs_zero,add_zero,max_eq_right hD]

/-- Scaled signed deficit and actual centers of nonnegative-radius balls. -/
def scaledInballDefect (C:Set E) (h:ℝ) (z:E) : ℝ :=
  (1-bodySupportSlack C (h•z))/h

def scaledInballCenters (C:Set E) (h t:ℝ) : Set E :=
  {z:E | closedBall (h•z) (1-t*h)⊆C}

variable [FiniteDimensional ℝ E]

theorem scaledInballCenters_eq_sublevel (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C)
    (hne:C.Nonempty) (e₀:E) (he₀:‖e₀‖=1) {h t:ℝ} (hh:0<h) (hr:0≤1-t*h) :
    scaledInballCenters C h t={z:E | scaledInballDefect C h z≤t} := by
  ext z
  change closedBall (h•z) (1-t*h)⊆C ↔ (1-bodySupportSlack C (h•z))/h≤t
  rw [closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ (h•z) hr,div_le_iff₀ hh]
  constructor <;> intro hx <;> linarith only [hx]

/-- Exact global coercivity from the ambient outer support bound; the
body may be nonsymmetric. No bounded-center hypothesis is used here. -/
theorem scaledInballDefect_coercive (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (e₀:E) (he₀:‖e₀‖=1) {h:ℝ} (hh:0<h)
    (hOuter:∀ u:E,‖u‖=1→bodySupport C u≤1+h) (z:E) :
    ‖z‖≤scaledInballDefect C h z+1 := by
  have hDir : ∃ u:E,‖u‖=1 ∧ ⟪u,z⟫_ℝ=‖z‖ := by
    by_cases hz:z=0
    · exact ⟨e₀,he₀,by simp [hz]⟩
    · have hzn := norm_pos_iff.mpr hz
      refine ⟨‖z‖⁻¹•z,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzn),inv_mul_cancel₀ hzn.ne']
      · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
        field_simp
  obtain ⟨u,hu,hinner⟩ := hDir
  have hsl := bodySupportSlack_le C hc hne e₀ he₀ (h•z) u hu
  rw [real_inner_smul_right,hinner] at hsl
  have hs := hOuter u hu
  unfold scaledInballDefect
  have hbound : ‖z‖-1≤(1-bodySupportSlack C (h•z))/h :=
    (le_div_iff₀ hh).2 (by nlinarith only [hsl,hs])
  linarith only [hbound]

omit [FiniteDimensional ℝ E] in
theorem outer_annulus_support_bound (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    {h:ℝ} (hOuter:C⊆closedBall (0:E) (1+h)) :
    ∀ u:E,‖u‖=1→bodySupport C u≤1+h := by
  intro u hu
  apply bodySupport_le_of_forall C hc hne
  intro y hy
  have hy' := hOuter hy
  rw [mem_closedBall,dist_zero_right] at hy'
  have hdot := real_inner_le_norm u y
  rw [hu,one_mul] at hdot
  exact hdot.trans hy'

#print axioms oneTip_sublevel_eq
#print axioms twoTip_sublevel_eq
#print axioms oneTip_profile_mix
#print axioms twoTip_profile_mix
#print axioms oneTip_profile_interior
#print axioms scaledInballCenters_eq_sublevel
#print axioms scaledInballDefect_coercive
end SharpMomentGeometry
