/- SPDX-License-Identifier: MIT -/
import SharpRadialPotentialSlope
import SharpVariancePotentialExchange
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual uniform-ball distance potential is radial. A derivative
of its radial profile at one gives a uniformly controlled expansion
on the whole thin annulus, in squared-radius coordinates. -/
theorem actual_unitBall_radial_linearization (e : E) (he : ‖e‖=1)
    {l ε : ℝ}
    (hDeriv : HasDerivAt (fun t : ℝ =>
      VarianceCut.distancePotential (unitBallProb : Measure E) (t • e)) l 1)
    (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x : E, |‖x‖-1|<δ →
      |VarianceCut.distancePotential (unitBallProb : Measure E) x-
        VarianceCut.distancePotential (unitBallProb : Measure E) e-
        (l/2)*(‖x‖^2-1)| ≤ ε * |‖x‖^2-1| := by
  let β := (unitBallProb : Measure E)
  let P := VarianceCut.distancePotential β
  obtain ⟨δ,hδ,hLin⟩ := SharpVarianceLocal.squaredRadiusPotential_linearization hDeriv hε
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hn : ‖x‖=‖‖x‖ • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),he,mul_one]
  have hrad : P x=P (‖x‖ • e) :=
    VarianceCut.potential_eq_of_norm_eq β (fun L => unitBallProb_map_isometry L) hn
  have hh := hLin ‖x‖ hx
  change |P (‖x‖ • e)-P ((1:ℝ) • e)-(l/2)*(‖x‖^2-1)|≤ε * |‖x‖^2-1| at hh
  rw [one_smul,← hrad] at hh
  exact hh

/-- Local true variance lower bound with the derivative of the actual
unit-ball potential as coefficient. The annulus condition is only on
the symmetric difference. The derivative is an explicit hypothesis;
it has not been evaluated by this theorem. -/
theorem actual_variance_local_radial_derivative_lower (e : E) (he : ‖e‖=1)
    {l ε : ℝ} (hl : 0≤l) (hε : 0<ε)
    (hDeriv : HasDerivAt (fun t : ℝ =>
      VarianceCut.distancePotential (unitBallProb : Measure E) (t • e)) l 1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, MeasurableSet K → Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      (∀ x∈K\closedBall (0:E) 1, |‖x‖-1|<δ) →
      (∀ x∈closedBall (0:E) 1\K, |‖x‖-1|<δ) →
      let α := normalizedVolume K
      let β := (unitBallProb : Measure E)
      let Mα := VarianceCut.innerSpaceMean α α
      let Mβ := VarianceCut.innerSpaceMean β β
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      0≤G ∧ Mα-Mβ≤(l+2*ε)*G ∧
      (VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β) ≥
        (2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G)*G := by
  let β := (unitBallProb : Measure E)
  let P := VarianceCut.distancePotential β
  let c := l/2+ε
  let s := P e-c
  obtain ⟨δ,hδ,hLin⟩ := actual_unitBall_radial_linearization e he hDeriv hε
  refine ⟨δ,hδ,?_⟩
  intro K hK hb hV hc hOut hIn
  dsimp only
  let α := normalizedVolume K
  let Mα := VarianceCut.innerSpaceMean α α
  let Mβ := VarianceCut.innerSpaceMean β β
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  have hlo : ∀ x∈K\closedBall (0:E) 1, P x-c*‖x‖^2≤s := by
    intro x hx
    have hh := hLin x (hOut x hx)
    change |P x-P e-(l/2)*(‖x‖^2-1)|≤ε * |‖x‖^2-1| at hh
    have hn : 1<‖x‖ := by
      simpa only [dist_zero_right] using
        lt_of_not_ge (fun hh => hx.2 (mem_closedBall.mpr hh))
    have hn' : 0≤‖x‖^2-1 := by nlinarith [norm_nonneg x]
    rw [abs_of_nonneg hn'] at hh
    have hh' := (abs_le.mp hh).2
    dsimp [s,c]
    linarith only [hh']
  have hhi : ∀ x∈closedBall (0:E) 1\K, s≤P x-c*‖x‖^2 := by
    intro x hx
    have hh := hLin x (hIn x hx)
    change |P x-P e-(l/2)*(‖x‖^2-1)|≤ε * |‖x‖^2-1| at hh
    have hn : ‖x‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hx.1
    have hn' : ‖x‖^2-1≤0 := by nlinarith [norm_nonneg x]
    rw [abs_of_nonpos hn'] at hh
    have hh' := (abs_le.mp hh).1
    dsimp [s,c]
    linarith only [hh']
  obtain ⟨hG,hMean,hGap⟩ :=
    actual_variance_gap_of_potential_exchange K hK hb hV hc c s hlo hhi
  change 0≤G at hG
  change Mα-Mβ≤2*c*G at hMean
  change VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β ≥
    (2-2*c*(Mα+Mβ))*G at hGap
  have hcEq : 2*c=l+2*ε := by unfold c; ring
  rw [hcEq] at hMean hGap
  have hL : 0≤l+2*ε := by linarith
  have hSum : Mα+Mβ ≤ 2*Mβ+(l+2*ε)*G := by linarith only [hMean]
  have hMul := mul_le_mul_of_nonneg_left hSum hL
  have hCoeff : 2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G ≤ 2-(l+2*ε)*(Mα+Mβ) := by
    nlinarith only [hMul]
  exact ⟨hG,hMean,(mul_le_mul_of_nonneg_right hCoeff hG).trans hGap⟩

#print axioms actual_unitBall_radial_linearization
#print axioms actual_variance_local_radial_derivative_lower
end ConvexDistancePolar
