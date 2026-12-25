/- SPDX-License-Identifier: MIT -/
import LinearBallSquaredRadius
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The same native variance gap as the derivative-based theorem, but
with a completely explicit cutoff coming from the kernel remainder. -/
theorem actual_variance_local_radial_gap_linear_cutoff
    (hd:2≤Module.finrank ℝ E) (e:E) (he:‖e‖=1)
    {ε:ℝ} (hε:0<ε) (K:Set E) (hK:MeasurableSet K)
    (hb:Bornology.IsBounded K)
    (hV:(volume:Measure E) K=(volume:Measure E) (closedBall (0:E) 1))
    (hc:(∫ x:E,x ∂normalizedVolume K)=0)
    (hOut:∀ x∈K\closedBall (0:E) 1,|‖x‖-1|<linearRadialLinearizationCutoff ε)
    (hIn:∀ x∈closedBall (0:E) 1\K,|‖x‖-1|<linearRadialLinearizationCutoff ε) :
      let β := (unitBallProb:Measure E)
      let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂β
      let α := normalizedVolume K
      let Mα := VarianceCut.innerSpaceMean α α
      let Mβ := VarianceCut.innerSpaceMean β β
      let G := (∫ x:E,‖x‖^2 ∂α)-(∫ x:E,‖x‖^2 ∂β)
      0≤G ∧ Mα-Mβ≤(l+2*ε)*G ∧
      (VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β) ≥
        (2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G)*G := by
  dsimp only
  let l := ∫ y:E,⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb:Measure E)
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  let β := (unitBallProb : Measure E)
  let P := VarianceCut.distancePotential β
  let c := l/2+ε
  let s := P e-c
  let α := normalizedVolume K
  let Mα := VarianceCut.innerSpaceMean α α
  let Mβ := VarianceCut.innerSpaceMean β β
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  have hlo : ∀ x∈K\closedBall (0:E) 1, P x-c*‖x‖^2≤s := by
    intro x hx
    have hh := actual_unitBall_radial_linearization_linear_cutoff hd e he hε x (hOut x hx).le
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
    have hh := actual_unitBall_radial_linearization_linear_cutoff hd e he hε x (hIn x hx).le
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

end ConvexDistancePolar
#print axioms ConvexDistancePolar.actual_variance_local_radial_gap_linear_cutoff
