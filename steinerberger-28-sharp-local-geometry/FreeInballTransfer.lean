/- SPDX-License-Identifier: MIT -/
import FreeInball
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite-scale comparison for an off-center inscribed ball. This uses
only the actual support function lower bound and the uniform support
bound away from a selected direction. -/
theorem freeInradius_support_lower
    (C : Set E) (hc : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty)
    (e : E) (he : ‖e‖=1) {h D η ρ : ℝ}
    (hh : 0<h) (hD : 0≤D) (hrho : 0≤ρ)
    (hmin : ∀ u:E, ‖u‖=1 → 1-(D+η)*h≤bodySupport C u)
    (haway : ∀ u:E, ‖u‖=1 → ρ≤‖u-e‖ → 1-η*h≤bodySupport C u) :
    1-(D/2+η+D*ρ/2)*h≤freeInradius C := by
  let x := (-(D/2*h))•e
  let r := 1-(D/2+η+D*ρ/2)*h
  obtain ⟨y,hy,hy0,hyB,hySl,hmax⟩ := freeInradius_attains C hc hcv hne e he
  by_cases hr : 0≤r
  · have hsl : r≤bodySupportSlack C x := by
      apply bodySupportSlack_mono_bound C hc hne e he
      intro u hu
      have hu1 := real_inner_le_norm u e
      have huNeg := real_inner_le_norm (-u) e
      rw [hu,he,one_mul] at hu1
      rw [norm_neg,hu,he,one_mul,inner_neg_left] at huNeg
      have hin : ⟪u,x⟫_ℝ = -(D/2*h)*⟪u,e⟫_ℝ := by
        unfold x
        rw [real_inner_smul_right]
      rw [hin]
      by_cases hnear : ‖u-e‖<ρ
      · have hdiff := real_inner_le_norm (e-u) e
        rw [inner_sub_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one,norm_sub_rev] at hdiff
        have hdot : 1-ρ≤⟪u,e⟫_ℝ := by linarith
        have hmul : (D/2*h)*(1-ρ)≤(D/2*h)*⟪u,e⟫_ℝ :=
          mul_le_mul_of_nonneg_left hdot (by positivity)
        have hsup := hmin u hu
        unfold r
        nlinarith only [hmul,hsup]
      · have hsup := haway u hu (le_of_not_gt hnear)
        have hdot : -1≤⟪u,e⟫_ℝ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdot (show 0≤D/2*h by positivity)
        unfold r
        nlinarith only [hmul,hsup,mul_nonneg (mul_nonneg hD hrho) hh.le]
    have hxB := (closedBall_subset_iff_supportSlack C hc hcv hne e he x hr).2 hsl
    have hxC : x∈C := hxB (mem_closedBall_self hr)
    exact hsl.trans (hmax x hxC)
  · exact (le_of_lt (lt_of_not_ge hr)).trans hy0

/-- A support minimum in a direction close to the selected tip and an almost
unit support in the opposite direction constrain the free radius by width. -/
theorem freeInradius_support_upper
    (C : Set E) (hc : IsCompact C) (hcv : Convex ℝ C) (hne : C.Nonempty)
    (e u : E) (he : ‖e‖=1) (hu : ‖u‖=1) {h D η:ℝ}
    (hmin : bodySupport C u≤1-(D-η)*h)
    (hopp : bodySupport C (-u)≤1+η*h) :
    freeInradius C≤1-(D/2-η)*h := by
  obtain ⟨x,hx,hr,hB,hs,_⟩ := freeInradius_attains C hc hcv hne e he
  have h₁ := (closedBall_subset_iff_bodySupport C hc hcv hne x hr).1 hB u hu
  have h₂ := (closedBall_subset_iff_bodySupport C hc hcv hne x hr).1 hB (-u) (by simpa using hu)
  rw [inner_neg_left] at h₂
  linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.freeInradius_support_lower
#print axioms SharpMomentGeometry.freeInradius_support_upper
