/- SPDX-License-Identifier: MIT -/
import SharpVarianceLocalTwoSided
import SharpRadialPotentialSlope
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Any continuous radial cost differentiable at radius one has a uniform relative comparison with the squared radial moment defect in a thin symmetric difference. -/
theorem radial_cost_exchange_twoSided
    (u : ℝ → ℝ) (hcont : Continuous u) {l ε : ℝ} (hε : 0<ε)
    (hDeriv : HasDerivAt u l 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, MeasurableSet K → Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∀ x∈K\closedBall (0:E) 1, |‖x‖-1|<δ) →
      (∀ x∈closedBall (0:E) 1\K, |‖x‖-1|<δ) →
      let α := normalizedVolume K
      let β := (unitBallProb : Measure E)
      let P := fun x : E => u ‖x‖
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      |(∫ x : E, P x ∂α)-(∫ x : E, P x ∂β)-(l/2)*G| ≤ ε*G := by
  let β := (unitBallProb : Measure E)
  let P := fun x : E => u ‖x‖
  let B := closedBall (0:E) 1
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hβeq : normalizedVolume B=β := rfl
  obtain ⟨δ,hδ,hLin⟩ := SharpVarianceLocal.squaredRadiusPotential_linearization hDeriv hε
  refine ⟨δ,hδ,?_⟩
  intro K hK hb hV hOut hIn
  dsimp only
  let α := normalizedVolume K
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  have hKvol : (volume : Measure E) K≠0 := hV.trans_ne hBvol
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKvol hb.measure_lt_top.ne
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  obtain ⟨_,hα₂⟩ := normalizedVolume_bounded_norm_moments K hK hb hKvol
  obtain ⟨_,hβ₂⟩ : Integrable (fun x : E => ‖x‖) β ∧ Integrable (fun x : E => ‖x‖^2) β := by
    rw [← hβeq]; exact normalizedVolume_bounded_norm_moments B hB isBounded_closedBall hBvol
  let c := l/2+ε
  let s := u 1-c
  let c' := -(l/2-ε)
  let s' := -(u 1)-c'
  have hOut' : ∀ x∈K\B, P x-c*‖x‖^2≤s ∧ -(P x)-c'*‖x‖^2≤s' := by
    intro x hx
    have hh := hLin ‖x‖ (hOut x hx)
    change |P x-u 1-(l/2)*(‖x‖^2-1)|≤ε * |‖x‖^2-1| at hh
    have hn : 1<‖x‖ := by
      simpa only [dist_zero_right] using lt_of_not_ge (fun hh => hx.2 (mem_closedBall.mpr hh))
    have hn' : 0≤‖x‖^2-1 := by nlinarith [norm_nonneg x]
    rw [abs_of_nonneg hn'] at hh
    have hh' := abs_le.mp hh
    dsimp [s,c,s',c']
    exact ⟨by linarith only [hh'.2],by linarith only [hh'.1]⟩
  have hIn' : ∀ x∈B\K, s≤P x-c*‖x‖^2 ∧ s'≤ -(P x)-c'*‖x‖^2 := by
    intro x hx
    have hh := hLin ‖x‖ (hIn x hx)
    change |P x-u 1-(l/2)*(‖x‖^2-1)|≤ε * |‖x‖^2-1| at hh
    have hn : ‖x‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hx.1
    have hn' : ‖x‖^2-1≤0 := by nlinarith [norm_nonneg x]
    rw [abs_of_nonpos hn'] at hh
    have hh' := abs_le.mp hh
    dsimp [s,c,s',c']
    exact ⟨by linarith only [hh'.1],by linarith only [hh'.2]⟩
  have hPc : Continuous P := hcont.comp continuous_norm
  have hiK : IntegrableOn P K volume :=
    (hPc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hiB : IntegrableOn P B volume := hPc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hPα : Integrable P α := by
    unfold α normalizedVolume
    exact hiK.smul_measure (by simp [hKvol])
  have hPβ : Integrable P β := by
    rw [← hβeq]
    unfold normalizedVolume
    exact hiB.smul_measure (by simp [hBvol])
  have hPβ' : Integrable P (normalizedVolume B) := by rw [hβeq];exact hPβ
  have hβ₂' : Integrable (fun x : E => ‖x‖^2) (normalizedVolume B) := by rw [hβeq];exact hβ₂
  have hUpper := normalizedVolume_radial_threshold_compare K B hK hB hV hKvol
    hb.measure_lt_top.ne P c s hPα hPβ' hα₂ hβ₂'
    (fun x hx => (hOut' x hx).1) (fun x hx => (hIn' x hx).1)
  have hLower := normalizedVolume_radial_threshold_compare K B hK hB hV hKvol
    hb.measure_lt_top.ne (fun x => -(P x)) c' s' hPα.neg hPβ'.neg hα₂ hβ₂'
    (fun x hx => (hOut' x hx).2) (fun x hx => (hIn' x hx).2)
  rw [hβeq] at hUpper hLower
  rw [integral_neg,integral_neg] at hLower
  change (∫ x, P x ∂α)-(∫ x, P x ∂β)≤c*G at hUpper
  change -(∫ x, P x ∂α)- -(∫ x, P x ∂β)≤c'*G at hLower
  change |(∫ x, P x ∂α)-(∫ x, P x ∂β)-(l/2)*G|≤ε*G
  apply abs_le.mpr
  dsimp [c,c'] at hUpper hLower
  exact ⟨by linarith only [hLower],by linarith only [hUpper]⟩


end ConvexDistancePolar
#print axioms ConvexDistancePolar.radial_cost_exchange_twoSided
