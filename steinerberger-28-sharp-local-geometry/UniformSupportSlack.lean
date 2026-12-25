/- SPDX-License-Identifier: MIT -/
import OffTipDirection
import FreeInball
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quantitative finite-height one-tip support slack estimate, uniform for
all scaled centers z in a bounded disk. -/
theorem supportSlack_single_tip_error (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (hd:2≤Module.finrank ℝ E) (e z:E) (he:‖e‖=1)
    {h D η ρ R : ℝ} (hh:0<h) (_hη:0≤η) (hρ:0<ρ) (hρsmall:ρ≤1/2)
    (hR:0≤R) (hz:‖z‖≤R)
    (hmin:∀ u:E,‖u‖=1 → 1-(D+η)*h≤bodySupport C u)
    (hminUp:∃ u:E,‖u‖=1 ∧ ‖u-e‖≤ρ ∧ bodySupport C u≤1-(D-η)*h)
    (haway:∀ u:E,‖u‖=1 → ρ≤‖u-e‖ →
      1-η*h≤bodySupport C u ∧ bodySupport C u≤1+η*h) :
    |(1-bodySupportSlack C (h•z))/h - max ‖z‖ (D+⟪e,z⟫_ℝ)|≤η+4*ρ*R := by
  let F := max ‖z‖ (D+⟪e,z⟫_ℝ)
  let A := (1-bodySupportSlack C (h•z))/h
  have hρR : 0≤ρ*R := mul_nonneg hρ.le hR
  have hUpper : A≤F+η+4*ρ*R := by
    have hsl : 1-(F+η+4*ρ*R)*h≤bodySupportSlack C (h•z) := by
      apply bodySupportSlack_mono_bound C hc hne e he
      intro u hu
      rw [real_inner_smul_right]
      by_cases ha : ρ≤‖u-e‖
      · have hs := (haway u hu ha).1
        have hdot := real_inner_le_norm u z
        rw [hu,one_mul] at hdot
        have hf : ‖z‖≤F := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_left (hdot.trans hf) hh.le
        nlinarith only [hs,hmul,mul_nonneg hρR hh.le]
      · have hdot := real_inner_le_norm (u-e) z
        rw [inner_sub_left] at hdot
        have hmul : ‖u-e‖*‖z‖≤ρ*R :=
          mul_le_mul (le_of_lt (lt_of_not_ge ha)) hz (norm_nonneg z) hρ.le
        have hf : D+⟪e,z⟫_ℝ≤F := le_max_right _ _
        have hsum : D+⟪u,z⟫_ℝ≤F+ρ*R := by linarith only [hdot,hmul,hf]
        have hmul2 := mul_le_mul_of_nonneg_left hsum hh.le
        have hs := hmin u hu
        nlinarith only [hs,hmul2,mul_nonneg hρR hh.le]
    unfold A
    apply (div_le_iff₀ hh).2
    linarith only [hsl]
  have hNorm : ‖z‖≤A+η+4*ρ*R := by
    obtain ⟨u,hu,hue,_,hdot⟩ := near_max_dot_away_both hd e z he hρ hρsmall
    have hs := (haway u hu hue).2
    have hsl := bodySupportSlack_le C hc hne e he (h•z) u hu
    rw [real_inner_smul_right] at hsl
    have hdot' : ‖z‖-4*ρ*R≤⟪u,z⟫_ℝ := by
      have hh := mul_le_mul_of_nonneg_left hz (show 0≤4*ρ by positivity)
      linarith only [hdot,hh]
    have hm := mul_le_mul_of_nonneg_left hdot' hh.le
    have heq : A*h=1-bodySupportSlack C (h•z) := by
      unfold A
      exact div_mul_cancel₀ _ hh.ne'
    have hprod : ‖z‖*h≤(A+η+4*ρ*R)*h := by
      nlinarith only [heq,hsl,hs,hm]
    exact le_of_mul_le_mul_right hprod hh
  have hPeak : D+⟪e,z⟫_ℝ≤A+η+4*ρ*R := by
    obtain ⟨u,hu,hue,hs⟩ := hminUp
    have hdot := real_inner_le_norm (e-u) z
    rw [inner_sub_left,norm_sub_rev] at hdot
    have hm : ‖u-e‖*‖z‖≤ρ*R := mul_le_mul hue hz (norm_nonneg z) hρ.le
    have hdot' : ⟪e,z⟫_ℝ-ρ*R≤⟪u,z⟫_ℝ := by linarith only [hdot,hm]
    have hM := mul_le_mul_of_nonneg_left hdot' hh.le
    have hsl := bodySupportSlack_le C hc hne e he (h•z) u hu
    rw [real_inner_smul_right] at hsl
    have heq : A*h=1-bodySupportSlack C (h•z) := by
      unfold A
      exact div_mul_cancel₀ _ hh.ne'
    have hprod : (D+⟪e,z⟫_ℝ)*h≤(A+η+4*ρ*R)*h := by
      nlinarith only [heq,hsl,hs,hM,mul_nonneg hρR hh.le]
    exact le_of_mul_le_mul_right hprod hh
  have hLow : F≤A+η+4*ρ*R := max_le hNorm hPeak
  change |A-F|≤_
  rw [abs_le]
  constructor <;> linarith

#print axioms supportSlack_single_tip_error
end SharpMomentGeometry
