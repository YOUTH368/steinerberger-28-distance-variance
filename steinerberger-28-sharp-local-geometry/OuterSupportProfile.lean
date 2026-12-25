/- SPDX-License-Identifier: MIT -/
import OuterSupportCore
import OffTipDirection
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Generic outer-support estimate from a maximal-height cap and uniform
off-cap support control. The choice of away directions is flexible. -/
theorem outerSupport_profile_error (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (hd:2≤Module.finrank ℝ E) (e z:E) (he:‖e‖=1)
    {h η ρ R P : ℝ} (hh:0<h) (hη:0≤η) (hρ:0<ρ) (hρsmall:ρ≤1/2)
    (hR:0≤R) (hz:‖z‖≤R) (Away:E→Prop)
    (hAwayBoth:∀ u:E,ρ≤‖u-e‖ → ρ≤‖u+e‖ → Away u)
    (hmax:∀ u:E,‖u‖=1 → bodySupport C u≤1+h)
    (haway:∀ u:E,‖u‖=1 → Away u →
      1-η*h≤bodySupport C u ∧ bodySupport C u≤1+η*h)
    (hnear:∀ u:E,‖u‖=1 → ¬Away u → 1-⟪u,z⟫_ℝ≤P+ρ*R)
    (hpeak:∃ u:E,‖u‖=1 ∧ 1+h≤bodySupport C u ∧ P≤1-⟪u,z⟫_ℝ) :
    |(bodyOuterSupport C (h•z)-1)/h-max ‖z‖ P|≤η+4*ρ*R := by
  let F := max ‖z‖ P
  let A := (bodyOuterSupport C (h•z)-1)/h
  have hρR : 0≤ρ*R := mul_nonneg hρ.le hR
  classical
  have hUpper : A≤F+η+4*ρ*R := by
    have hs : bodyOuterSupport C (h•z)≤1+(F+η+4*ρ*R)*h := by
      apply bodyOuterSupport_mono_bound C hc hne e he
      intro u hu
      rw [real_inner_smul_right]
      by_cases ha : Away u
      · have hs := (haway u hu ha).2
        have hdot := real_inner_le_norm u (-z)
        rw [hu,one_mul,norm_neg,inner_neg_right] at hdot
        have hf : ‖z‖≤F := le_max_left _ _
        have hm := mul_le_mul_of_nonneg_left (hdot.trans hf) hh.le
        nlinarith only [hs,hm,mul_nonneg hρR hh.le]
      · have hs := hmax u hu
        have hdot := hnear u hu ha
        have hf : P≤F := le_max_right _ _
        have hm := mul_le_mul_of_nonneg_left (show 1-⟪u,z⟫_ℝ≤F+ρ*R by linarith only [hdot,hf]) hh.le
        nlinarith only [hs,hm,mul_nonneg hρR hh.le,mul_nonneg hη hh.le]
    unfold A
    apply (div_le_iff₀ hh).2
    linarith only [hs]
  have hNorm : ‖z‖≤A+η+4*ρ*R := by
    obtain ⟨u,hu,hue,hun,hdot⟩ := near_max_dot_away_both hd e (-z) he hρ hρsmall
    rw [norm_neg,inner_neg_right] at hdot
    have hs := (haway u hu (hAwayBoth u hue hun)).1
    have houter := bodyOuterSupport_ge C hc hne e he (h•z) u hu
    rw [real_inner_smul_right] at houter
    have hdot' : ‖z‖-4*ρ*R≤-⟪u,z⟫_ℝ := by
      have hz' := mul_le_mul_of_nonneg_left hz (show 0≤4*ρ by positivity)
      linarith only [hdot,hz']
    have hm := mul_le_mul_of_nonneg_left hdot' hh.le
    have heq : A*h=bodyOuterSupport C (h•z)-1 := by
      unfold A
      exact div_mul_cancel₀ _ hh.ne'
    have hp : ‖z‖*h≤(A+η+4*ρ*R)*h := by
      nlinarith only [heq,houter,hs,hm]
    exact le_of_mul_le_mul_right hp hh
  have hPeak : P≤A+η+4*ρ*R := by
    obtain ⟨u,hu,hSup,hP⟩ := hpeak
    have houter := bodyOuterSupport_ge C hc hne e he (h•z) u hu
    rw [real_inner_smul_right] at houter
    have hMul := mul_le_mul_of_nonneg_left hP hh.le
    have heq : A*h=bodyOuterSupport C (h•z)-1 := by
      unfold A
      exact div_mul_cancel₀ _ hh.ne'
    have hp : P*h≤(A+η+4*ρ*R)*h := by
      nlinarith only [heq,houter,hSup,hMul,mul_nonneg hρR hh.le,mul_nonneg hη hh.le]
    exact le_of_mul_le_mul_right hp hh
  have hLow : F≤A+η+4*ρ*R := max_le hNorm hPeak
  change |A-F|≤_
  rw [abs_le]
  constructor <;> linarith

theorem outerSupport_single_tip_error (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (hd:2≤Module.finrank ℝ E) (e z:E) (he:‖e‖=1)
    {h η ρ R : ℝ} (hh:0<h) (hη:0≤η) (hρ:0<ρ) (hρsmall:ρ≤1/2)
    (hR:0≤R) (hz:‖z‖≤R)
    (hmax:∀ u:E,‖u‖=1 → bodySupport C u≤1+h)
    (haway:∀ u:E,‖u‖=1 → ρ≤‖u-e‖ →
      1-η*h≤bodySupport C u ∧ bodySupport C u≤1+η*h)
    (hpeak:1+h≤bodySupport C e) :
    |(bodyOuterSupport C (h•z)-1)/h - max ‖z‖ (1-⟪e,z⟫_ℝ)|≤η+4*ρ*R := by
  apply outerSupport_profile_error C hc hne hd e z he hh hη hρ hρsmall hR hz
    (fun u=>ρ≤‖u-e‖) (fun _ hu _=>hu) hmax haway
  · intro u hu hnear
    have hi := real_inner_le_norm (e-u) z
    rw [inner_sub_left,norm_sub_rev] at hi
    have hm : ‖u-e‖*‖z‖≤ρ*R :=
      mul_le_mul (le_of_lt (lt_of_not_ge hnear)) hz (norm_nonneg z) hρ.le
    linarith only [hi,hm]
  · exact ⟨e,he,hpeak,le_rfl⟩

theorem outerSupport_two_tip_error (C:Set E) (hc:IsCompact C) (hne:C.Nonempty)
    (hd:2≤Module.finrank ℝ E) (e z:E) (he:‖e‖=1)
    {h η ρ R : ℝ} (hh:0<h) (hη:0≤η) (hρ:0<ρ) (hρsmall:ρ≤1/2)
    (hR:0≤R) (hz:‖z‖≤R)
    (hmax:∀ u:E,‖u‖=1 → bodySupport C u≤1+h)
    (haway:∀ u:E,‖u‖=1 → ρ≤‖u-e‖ → ρ≤‖u+e‖ →
      1-η*h≤bodySupport C u ∧ bodySupport C u≤1+η*h)
    (hpeak:1+h≤bodySupport C e) (hpeakNeg:1+h≤bodySupport C (-e)) :
    |(bodyOuterSupport C (h•z)-1)/h - max ‖z‖ (1+|⟪e,z⟫_ℝ|)|≤η+4*ρ*R := by
  apply outerSupport_profile_error C hc hne hd e z he hh hη hρ hρsmall hR hz
    (fun u=>ρ≤‖u-e‖ ∧ ρ≤‖u+e‖) (fun _ h1 h2=>⟨h1,h2⟩) hmax
    (fun u hu ha=>haway u hu ha.1 ha.2)
  · intro u hu hnear
    have hcases : ‖u-e‖<ρ ∨ ‖u+e‖<ρ := by
      by_cases h1 : ρ≤‖u-e‖
      · exact Or.inr (lt_of_not_ge (fun h2=>hnear ⟨h1,h2⟩))
      · exact Or.inl (lt_of_not_ge h1)
    rcases hcases with hn | hn
    · have hi := real_inner_le_norm (e-u) z
      rw [inner_sub_left,norm_sub_rev] at hi
      have hm : ‖u-e‖*‖z‖≤ρ*R :=
        mul_le_mul hn.le hz (norm_nonneg z) hρ.le
      linarith only [hi,hm,neg_abs_le (⟪e,z⟫_ℝ)]
    · have hi := real_inner_le_norm ((-e)-u) z
      rw [inner_sub_left,inner_neg_left,norm_sub_rev,sub_neg_eq_add] at hi
      have hm : ‖u+e‖*‖z‖≤ρ*R :=
        mul_le_mul hn.le hz (norm_nonneg z) hρ.le
      linarith only [hi,hm,le_abs_self (⟪e,z⟫_ℝ)]
  · by_cases hsign : 0≤⟪e,z⟫_ℝ
    · refine ⟨-e,by simpa using he,hpeakNeg,?_⟩
      rw [inner_neg_left,abs_of_nonneg hsign]
      linarith
    · refine ⟨e,he,hpeak,?_⟩
      rw [abs_of_neg (lt_of_not_ge hsign)]
      linarith

#print axioms outerSupport_profile_error
#print axioms outerSupport_single_tip_error
#print axioms outerSupport_two_tip_error
end SharpMomentGeometry
