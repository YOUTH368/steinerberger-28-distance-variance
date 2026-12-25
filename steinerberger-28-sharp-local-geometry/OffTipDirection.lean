/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_unit_orthogonal_of_dim_two (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) : ∃ w:E, ‖w‖=1 ∧ ⟪e,w⟫_ℝ=0 := by
  have he0 : e≠0 := by intro h; simp [h] at he
  let V := (ℝ∙e)ᗮ
  have hDim := (ℝ∙e).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton he0] at hDim
  have hV : 0<Module.finrank ℝ V := by unfold V; omega
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  let z : E := v
  have hz0 : z≠0 := by
    intro hz
    exact hv (Subtype.ext hz)
  have hzn : 0<‖z‖ := norm_pos_iff.mpr hz0
  let w := ‖z‖⁻¹•z
  have hw : ‖w‖=1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzn),inv_mul_cancel₀ hzn.ne']
  have hzE : ⟪e,z⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  refine ⟨w,hw,?_⟩
  unfold w
  rw [real_inner_smul_right,hzE,mul_zero]

/-- Perturb one unit tip by a controlled angle, keeping distance at least
rho from both antipodal tips. A rational sphere parametrization avoids
trigonometric choices. -/
theorem unit_near_tip_away_both
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    {ρ:ℝ} (hρ:0<ρ) (hρsmall:ρ≤1/2) :
    ∃ u:E, ‖u‖=1 ∧ ρ≤‖u-e‖ ∧ ρ≤‖u+e‖ ∧ ‖u-e‖≤3*ρ := by
  obtain ⟨w,hw,hew⟩ := exists_unit_orthogonal_of_dim_two hd e he
  let a := (1-ρ^2)/(1+ρ^2)
  let b := 2*ρ/(1+ρ^2)
  let u := a•e+b•w
  have hden : 0<1+ρ^2 := by positivity
  have hρ2 : ρ^2≤1 := by nlinarith
  have ha0 : 0≤a := div_nonneg (by linarith) hden.le
  have ha1 : a≤1 := (div_le_one hden).mpr (by linarith [sq_nonneg ρ])
  have hb0 : 0≤b := by unfold b; positivity
  have hbLo : ρ≤b := by
    apply (le_div_iff₀ hden).2
    have hh := mul_le_mul_of_nonneg_left hρ2 hρ.le
    nlinarith
  have hbHi : b≤2*ρ := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hρ.le (sq_nonneg ρ)]
  have hA : 1-a≤2*ρ^2 := by
    have hh : 1-a=(2*ρ^2)/(1+ρ^2) := by unfold a; field_simp; ring
    rw [hh]
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg (ρ^2)]
  have hab : a^2+b^2=1 := by
    unfold a b
    field_simp
    ring
  have hu : ‖u‖=1 := by
    have hsq := norm_add_sq_real (a•e) (b•w)
    rw [real_inner_smul_left,real_inner_smul_right,hew,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha0,abs_of_nonneg hb0,
      he,hw,mul_one,mul_one,mul_zero,mul_zero,mul_zero,add_zero] at hsq
    change ‖u‖^2=a^2+b^2 at hsq
    nlinarith [norm_nonneg u]
  have hwe : ⟪w,e⟫_ℝ=0 := by rw [real_inner_comm,hew]
  have hdot : ⟪w,u⟫_ℝ=b := by
    unfold u
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hwe,
      real_inner_self_eq_norm_sq,hw]
    ring
  have hminus : b≤‖u-e‖ := by
    have hh := real_inner_le_norm w (u-e)
    rw [inner_sub_right,hdot,hwe,sub_zero,hw,one_mul] at hh
    exact hh
  have hplus : b≤‖u+e‖ := by
    have hh := real_inner_le_norm w (u+e)
    rw [inner_add_right,hdot,hwe,add_zero,hw,one_mul] at hh
    exact hh
  have hdist : ‖u-e‖≤3*ρ := by
    have heq : u-e=(a-1)•e+b•w := by unfold u; rw [sub_smul,one_smul]; abel
    rw [heq]
    calc
      _≤‖(a-1)•e‖+‖b•w‖ := norm_add_le _ _
      _=(1-a)+b := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,he,hw,
          abs_of_nonpos (sub_nonpos.mpr ha1),abs_of_nonneg hb0,mul_one,mul_one]
        ring
      _≤_ := by nlinarith [mul_le_mul_of_nonneg_left hρsmall hρ.le]
  exact ⟨u,hu,hbLo.trans hminus,hbLo.trans hplus,hdist⟩

/-- Any unit vector can be approximated within 4 rho by one outside
both antipodal rho-neighborhoods. -/
theorem unit_approx_away_both (hd:2≤Module.finrank ℝ E)
    (e v:E) (he:‖e‖=1) (hv:‖v‖=1)
    {ρ:ℝ} (hρ:0<ρ) (hρsmall:ρ≤1/2) :
    ∃ u:E, ‖u‖=1 ∧ ρ≤‖u-e‖ ∧ ρ≤‖u+e‖ ∧ ‖u-v‖≤4*ρ := by
  by_cases hve : ρ≤‖v-e‖
  · by_cases hvee : ρ≤‖v+e‖
    · exact ⟨v,hv,hve,hvee,by rw [sub_self,norm_zero]; positivity⟩
    · obtain ⟨u,hu,hmin,hplus,hdist⟩ := unit_near_tip_away_both hd e he hρ hρsmall
      have heq₁ : -u-e= -(u+e) := by abel
      have heq₂ : -u+e= -(u-e) := by abel
      have htri := norm_add_le (-u+e) (-e-v)
      rw [show -u+e+(-e-v)= -u-v by abel,heq₂,norm_neg,
        show -e-v= -(v+e) by abel,norm_neg] at htri
      refine ⟨-u,by simpa using hu,?_,?_,?_⟩
      · rwa [heq₁,norm_neg]
      · rwa [heq₂,norm_neg]
      · linarith only [htri,hdist,lt_of_not_ge hvee]
  · obtain ⟨u,hu,hmin,hplus,hdist⟩ := unit_near_tip_away_both hd e he hρ hρsmall
    have htri := norm_add_le (u-e) (e-v)
    rw [sub_add_sub_cancel,norm_sub_rev e v] at htri
    exact ⟨u,hu,hmin,hplus,by linarith only [htri,hdist,lt_of_not_ge hve]⟩

/-- The best linear support direction can be approximated uniformly by
a direction outside both shrinking tip neighborhoods. This is the only
dimension-at-least-two ingredient needed for the uniform slack law. -/
theorem near_max_dot_away_both (hd:2≤Module.finrank ℝ E)
    (e z:E) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ) (hρsmall:ρ≤1/2) :
    ∃ u:E, ‖u‖=1 ∧ ρ≤‖u-e‖ ∧ ρ≤‖u+e‖ ∧
      ‖z‖-4*ρ*‖z‖≤⟪u,z⟫_ℝ := by
  by_cases hz : z=0
  · obtain ⟨u,hu,hmin,hplus,_⟩ := unit_near_tip_away_both hd e he hρ hρsmall
    exact ⟨u,hu,hmin,hplus,by simp [hz]⟩
  · have hzn := norm_pos_iff.mpr hz
    let v := ‖z‖⁻¹•z
    have hv : ‖v‖=1 := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzn),inv_mul_cancel₀ hzn.ne']
    have hvz : ⟪v,z⟫_ℝ=‖z‖ := by
      unfold v
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    obtain ⟨u,hu,hmin,hplus,hdist⟩ := unit_approx_away_both hd e v he hv hρ hρsmall
    have hh := real_inner_le_norm (v-u) z
    rw [inner_sub_left,hvz,norm_sub_rev] at hh
    have hB := mul_le_mul_of_nonneg_right hdist (norm_nonneg z)
    exact ⟨u,hu,hmin,hplus,by linarith only [hh,hB]⟩

#print axioms exists_unit_orthogonal_of_dim_two
#print axioms unit_approx_away_both
#print axioms near_max_dot_away_both
end SharpMomentGeometry
