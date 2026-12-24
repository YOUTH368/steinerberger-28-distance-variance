/- SPDX-License-Identifier: MIT -/
import InwardCapActualLimit
import InwardCapCoefficientGap
import IsometryTransportCore
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology InnerProductSpace

namespace InwardCapMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal unit-ball volumes do not depend on which unit direction cuts
the cap: orthogonal complements have equal dimension and preserve Haar volume
under an actual linear isometry. -/
theorem transverse_volume_independent (e₁ e₂ : E) (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) :
    (volume : Measure (ℝ ∙ e₁)ᗮ).real (closedBall 0 1) =
      (volume : Measure (ℝ ∙ e₂)ᗮ).real (closedBall 0 1) := by
  let L₁ : Submodule ℝ E := ℝ ∙ e₁
  let L₂ : Submodule ℝ E := ℝ ∙ e₂
  have he₁' : e₁≠0 := by intro h; simp [h] at he₁
  have he₂' : e₂≠0 := by intro h; simp [h] at he₂
  have hL₁ : Module.finrank ℝ L₁=1 := finrank_span_singleton he₁'
  have hL₂ : Module.finrank ℝ L₂=1 := finrank_span_singleton he₂'
  have hdim : Module.finrank ℝ L₁ᗮ = Module.finrank ℝ L₂ᗮ := by
    have hh₁ := L₁.finrank_add_finrank_orthogonal
    have hh₂ := L₂.finrank_add_finrank_orthogonal
    omega
  let J : L₁ᗮ ≃ₗᵢ[ℝ] L₂ᗮ := ConvexDistancePolar.modelIsometry hdim
  have h := ConvexDistancePolar.volume_isometry_preimage J
    (closedBall (0:L₂ᗮ) 1) isClosed_closedBall.measurableSet
  rw [ConvexDistancePolar.isometry_preimage_closedBall,map_zero] at h
  exact congrArg ENNReal.toReal h

theorem capCoefficient_direction_independent (e₁ e₂:E) (he₁:‖e₁‖=1) (he₂:‖e₂‖=1) :
    capCoefficient e₁=capCoefficient e₂ := by
  unfold capCoefficient
  dsimp only
  rw [transverse_volume_independent e₁ e₂ he₁ he₂]

theorem capNormalizedDefect_direction_independent (e₁ e₂:E) (he₁:‖e₁‖=1) (he₂:‖e₂‖=1)
    {h : ℝ} (hh : 0≤h) (hh1 : h≤1) (hd : 2≤Module.finrank ℝ E) :
    capNormalizedDefect e₁ h = capNormalizedDefect e₂ h := by
  unfold capNormalizedDefect
  rw [open_cap_weighted_moment e₁ he₁ hh hh1 hd,
    open_cap_weighted_moment e₂ he₂ hh hh1 hd,
    transverse_volume_independent e₁ e₂ he₁ he₂]

/-- Uniform actual lower bound for the inward branch, including varying
directions of the cutting planes and varying convex competitors. -/
theorem inward_branch_uniform_lower (e₀ : E) (he₀ : ‖e₀‖=1)
    (hd : 2≤Module.finrank ℝ E) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ (e : E) (_he : ‖e‖=1) (K : Set E) (_hcv : Convex ℝ K)
        (_hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K),
        (∀ x∈K, ⟪e,x⟫_ℝ≤1-h) →
        (capCoefficient e₀-ε)*h^(((Module.finrank ℝ E:ℝ)+3)/2) ≤
          (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume K) -
          (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1)) := by
  have hlim := actual_inward_cap_limit e₀ he₀ hd
  have hnear := hlim.eventually (Ioi_mem_nhds (sub_lt_self (capCoefficient e₀) hε))
  have hsmall₀ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
  have hsmall₁ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear,hsmall₀,hsmall₁] with h hn hp hl
  intro e he K hcv hV hs
  change capCoefficient e₀-ε < capNormalizedDefect e₀ h /
      h^(((Module.finrank ℝ E:ℝ)+3)/2) at hn
  have hp' : 0<h := hp
  have hlow := (lt_div_iff₀ (Real.rpow_pos_of_pos hp' _)).mp hn
  rw [capNormalizedDefect_direction_independent e₀ e he₀ he hp'.le hl.le hd] at hlow
  exact hlow.le.trans (convex_defect_ge_open_cap K hcv hV e h hs)

def transverseVolumeRatio (e : E) : ℝ :=
    (volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1) /
      (volume : Measure E).real (closedBall (0:E) 1)

def coneMomentCandidateCoefficient (e : E) : ℝ :=
  let d : ℝ := Module.finrank ℝ E
  8*(transverseVolumeRatio e)*(Real.sqrt (2*(d+2)/d))^(d-1) /
    (d^2*(d+1)*(d+3))

theorem capCoefficient_explicit (e : E) :
    let d : ℝ := Module.finrank ℝ E
    capCoefficient e = 2^((d+5)/2) * (transverseVolumeRatio e)/((d+1)*(d+3)) := by
  dsimp only
  unfold capCoefficient transverseVolumeRatio
  let d : ℝ := Module.finrank ℝ E
  have hp : (2:ℝ)^((d+5)/2) = 4*2^((d+1)/2) := by
    rw [show (d+5)/2=2+(d+1)/2 by ring, Real.rpow_add (by norm_num)]
    norm_num [Real.rpow_natCast]
  change (2/(d+1))*(volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1) /
    (volume : Measure E).real (closedBall (0:E) 1) *
    (2^((d+1)/2)*2/(d+3)) =
    2^((d+5)/2)*((volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1) /
      (volume : Measure E).real (closedBall (0:E) 1))/((d+1)*(d+3))
  rw [hp]
  field_simp
  ring

/-- Explicit scalar separation: the candidate outward coefficient is smaller
than three quarters of the exact actual inward-cap coefficient. -/
theorem actual_inward_coefficient_gap (e : E) (hd : 2≤Module.finrank ℝ E) :
    coneMomentCandidateCoefficient e < (3/4)*capCoefficient e := by
  have hW : 0 < transverseVolumeRatio e := by
    unfold transverseVolumeRatio
    have h₁ : 0 < (volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
    have h₂ : 0 < (volume : Measure E).real (closedBall (0:E) 1) :=
      ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
    exact div_pos h₁ h₂
  have hd' : (2:ℝ)≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  unfold coneMomentCandidateCoefficient
  rw [capCoefficient_explicit]
  exact cone_vs_cap_coefficient_gap hd' hW

end InwardCapMoment
#print axioms InwardCapMoment.transverse_volume_independent
#print axioms InwardCapMoment.capCoefficient_direction_independent
#print axioms InwardCapMoment.capNormalizedDefect_direction_independent
#print axioms InwardCapMoment.inward_branch_uniform_lower
#print axioms InwardCapMoment.actual_inward_coefficient_gap
