/- SPDX-License-Identifier: MIT -/
import SharpVarianceLocalTwoSided
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Two-sided native local expansion of the true pair-distance variance.
For a convex, equal-volume, centered near-ball competitor, the error
from the leading radial-moment factor is controlled by ε G, squared
mismatch mass, and the square of the mean variation. In particular it
applies to an asymptotic witness with mismatch squared negligible
relative to the leading radial-moment defect. -/
theorem actual_convex_variance_local_twoSided_error
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {ε R : ℝ} (hε : 0<ε) (hR : 1≤R) :
    let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, IsClosed K → Convex ℝ K → Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)<δ →
      (∀ x∈K, ‖x‖≤R) →
      let α := normalizedVolume K
      let β := (unitBallProb : Measure E)
      let Mα := VarianceCut.innerSpaceMean α α
      let Mβ := VarianceCut.innerSpaceMean β β
      let Δ := (volume : Measure E).real (K\closedBall (0:E) 1)/(volume : Measure E).real (closedBall (0:E) 1)
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      let F := 2*ε*G+4*R*Δ^2
      0≤G ∧ |Mα-Mβ-l*G|≤F ∧
      |(VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β)-
        (2-2*Mβ*l)*G| ≤ 2*Mβ*F+(l*G+F)^2 := by
  dsimp only
  let B := closedBall (0:E) 1
  let β := (unitBallProb : Measure E)
  let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let Mβ := VarianceCut.innerSpaceMean β β
  let P := VarianceCut.distancePotential β
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hDer := actual_unitBall_radial_hasDerivAt hd e he
  obtain ⟨δ₁,hδ₁,hPot⟩ := actual_unitBall_potential_exchange_twoSided e he hε hDer
  obtain ⟨δ₂,hδ₂,hLower⟩ := actual_convex_variance_local_hausdorff_lower hd e he hε
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro K hK hcv hb hV hc hH hRK
  let α := normalizedVolume K
  let Mα := VarianceCut.innerSpaceMean α α
  let Δ := (volume : Measure E).real (K\B)/(volume : Measure E).real B
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  let F := 2*ε*G+4*R*Δ^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hKvol : (volume : Measure E) K≠0 := hV.trans_ne hBvol
  have hβeq : normalizedVolume B=β := rfl
  have hne : K.Nonempty := by
    by_contra! hEmpty
    exact hKvol (by rw [hEmpty,measure_empty])
  obtain ⟨hOut,hIn⟩ := convex_hausdorff_symmetricDifference_annulus K hK hcv hb hne
    (hH.trans_le (min_le_left _ _))
  obtain ⟨hG,_,_⟩ := hLower K hK hcv hb hV hc (hH.trans_le (min_le_right _ _))
  change 0≤G at hG
  have hP := hPot K hK.measurableSet hb hV hOut hIn
  change |(∫ x : E, P x ∂α)-(∫ x : E, P x ∂β)-(l/2)*G|≤ε*G at hP
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKvol hb.measure_lt_top.ne
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  obtain ⟨hα₁,hα₂⟩ := normalizedVolume_bounded_norm_moments K hK.measurableSet hb hKvol
  obtain ⟨hβ₁,hβ₂⟩ : Integrable (fun x : E => ‖x‖) β ∧ Integrable (fun x : E => ‖x‖^2) β := by
    rw [← hβeq]; exact normalizedVolume_bounded_norm_moments B hB isBounded_closedBall hBvol
  unfold P at hP
  rw [VarianceCut.potential_integral α β hα₁ hβ₁,
    VarianceCut.potential_integral β β hβ₁ hβ₁] at hP
  let Mαβ := VarianceCut.innerSpaceMean α β
  change |Mαβ-Mβ-(l/2)*G|≤ε*G at hP
  have hRB (x : E) (hx : x∈B) : ‖x‖≤R :=
    (by simpa only [dist_zero_right] using mem_closedBall.mp hx : ‖x‖≤1).trans hR
  have hEnergy := normalizedVolume_pairMean_energy_bound K B hK.measurableSet hB
    hb isBounded_closedBall hV hKvol R hRK hRB
  change |Mα+VarianceCut.innerSpaceMean (normalizedVolume B) (normalizedVolume B)-
      2*VarianceCut.innerSpaceMean α (normalizedVolume B)|≤4*R*Δ^2 at hEnergy
  rw [hβeq] at hEnergy
  change |Mα+Mβ-2*Mαβ|≤4*R*Δ^2 at hEnergy
  have hM : |Mα-Mβ-l*G|≤F := by
    have heq : Mα-Mβ-l*G = (Mα+Mβ-2*Mαβ)+2*(Mαβ-Mβ-(l/2)*G) := by ring
    rw [heq]
    calc
      _ ≤ |Mα+Mβ-2*Mαβ|+|2*(Mαβ-Mβ-(l/2)*G)| := abs_add_le _ _
      _ ≤ 4*R*Δ^2+2*(ε*G) := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        exact add_le_add hEnergy (mul_le_mul_of_nonneg_left hP (by norm_num))
      _ = F := by unfold F; ring
  let dM := Mα-Mβ
  have hMb : 0≤Mβ := integral_nonneg fun _ => norm_nonneg _
  have hdM : |dM| ≤ l*G+F := by
    calc
      _ = |(dM-l*G)+l*G| := by rw [sub_add_cancel]
      _ ≤ |dM-l*G|+|l*G| := abs_add_le _ _
      _ ≤ F+l*G := by rw [abs_of_nonneg (mul_nonneg hl hG)]; exact add_le_add hM le_rfl
      _ = _ := add_comm _ _
  have hdM₂ : dM^2≤(l*G+F)^2 := by
    rw [← sq_abs dM]
    exact pow_le_pow_left₀ (abs_nonneg _) hdM 2
  have hVα := VarianceCut.centered_pair_square α hα₁ hα₂ hc
  have hVβ := VarianceCut.centered_pair_square β hβ₁ hβ₂ unitBallProb_centroid_zero
  have hEq : VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β-
      (2-2*Mβ*l)*G = -2*Mβ*(dM-l*G)-dM^2 := by
    change ((∫ p : E×E, ‖p.1-p.2‖^2 ∂α.prod α)-Mα^2)-
      ((∫ p : E×E, ‖p.1-p.2‖^2 ∂β.prod β)-Mβ^2)-
      (2-2*Mβ*l)*G = _
    rw [hVα,hVβ]
    unfold G dM
    ring
  refine ⟨hG,hM,?_⟩
  change |VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β-
    (2-2*Mβ*l)*G|≤2*Mβ*F+(l*G+F)^2
  rw [hEq]
  calc
    _ ≤ |-2*Mβ*(dM-l*G)|+|dM^2| := abs_sub _ _
    _ = 2*Mβ*|dM-l*G|+dM^2 := by
      rw [abs_mul,abs_of_nonpos (by linarith : -2*Mβ≤0),abs_of_nonneg (sq_nonneg dM)]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) hdM₂

#print axioms actual_convex_variance_local_twoSided_error
end ConvexDistancePolar
