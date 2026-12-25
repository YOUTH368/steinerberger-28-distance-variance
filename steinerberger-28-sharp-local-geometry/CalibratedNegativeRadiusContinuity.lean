/- SPDX-License-Identifier: MIT -/
import RadialAnnulusClamp
set_option warningAsError true
noncomputable section
open Set Metric
namespace OutwardTopGraph

/-- Select one level margin that controls both endpoints of the inner and
outer negative sublevel annuli. This is a scalar lemma independent of the
body and transverse dimension. -/
theorem calibrated_negative_radii_nearby {T τ ε:ℝ}
    (hτ:0<τ) (hτD:τ<calibratedNegativeDepth T) (hε:0<ε) :
    ∃ η:ℝ, 0<η ∧ 0<τ-η ∧ τ+η<calibratedNegativeDepth T ∧
      |calibratedNegativeInnerRadius T τ-calibratedNegativeInnerRadius T (τ-η)|<ε ∧
      |calibratedNegativeOuterRadius T τ-calibratedNegativeOuterRadius T (τ-η)|<ε ∧
      |calibratedNegativeInnerRadius T (τ+η)-calibratedNegativeInnerRadius T τ|<ε ∧
      |calibratedNegativeOuterRadius T (τ+η)-calibratedNegativeOuterRadius T τ|<ε := by
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  have ha : Continuous a := continuous_negative_inner_radius T
  have hb : Continuous b := continuous_negative_outer_radius T
  obtain ⟨δa,hδa,haδ⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x:=τ)) ε hε
  obtain ⟨δb,hδb,hbδ⟩ := Metric.continuousAt_iff.mp (hb.continuousAt (x:=τ)) ε hε
  let η := min (δa/2) (min (δb/2) (min (τ/2) ((calibratedNegativeDepth T-τ)/2)))
  have hη : 0<η := by
    unfold η
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by linarith only [hτD])))
  have hηa : η≤δa/2 := min_le_left _ _
  have hηb : η≤δb/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hητ : η≤τ/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηD : η≤(calibratedNegativeDepth T-τ)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hminus (δ:ℝ) (hδ:0<δ) (hηδ:η≤δ/2) : dist (τ-η) τ<δ := by
    rw [Real.dist_eq,show τ-η-τ= -η by ring,abs_neg,abs_of_pos hη]
    linarith
  have hplus (δ:ℝ) (hδ:0<δ) (hηδ:η≤δ/2) : dist (τ+η) τ<δ := by
    rw [Real.dist_eq,show τ+η-τ=η by ring,abs_of_pos hη]
    linarith
  have hAm := haδ (hminus δa hδa hηa)
  have hBm := hbδ (hminus δb hδb hηb)
  have hAp := haδ (hplus δa hδa hηa)
  have hBp := hbδ (hplus δb hδb hηb)
  rw [Real.dist_eq,abs_sub_comm] at hAm hBm
  rw [Real.dist_eq] at hAp hBp
  exact ⟨η,hη,by linarith only [hητ,hτ],by linarith only [hηD,hτD],hAm,hBm,hAp,hBp⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_negative_radii_nearby
