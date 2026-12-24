/- SPDX-License-Identifier: MIT -/
import NegativeTypeVarianceNarrow
import UnitBallConvexVarianceStabilityNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unnormalize a genuinely finite positive Haar probability for integrability. -/
theorem normalizedVolume_integrableOn_of_integrable (K : Set E)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞)
    (f : E→ℝ) (hf : Integrable f (normalizedVolume K)) :
    IntegrableOn f K volume := by
  have hh := hf.smul_measure (c:=(volume : Measure E) K) hfin
  rw [normalizedVolume,smul_smul,ENNReal.mul_inv_cancel hvol hfin,one_smul] at hh
  exact hh

theorem integral_normalizedVolume_real (K : Set E) (f : E→ℝ) :
    (∫ x, f x ∂normalizedVolume K) =
      ((volume : Measure E).real K)⁻¹*(∫ x in K, f x) := by
  rw [normalizedVolume,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

/-- Equal-volume normalized Haar integral exchange at a separating threshold. -/
theorem normalizedVolume_exchange_le (K B : Set E) (hK : MeasurableSet K)
    (hB : MeasurableSet B) (hV : (volume : Measure E) K=(volume : Measure E) B)
    (hV₀ : (volume : Measure E) K≠0) (hVfin : (volume : Measure E) K≠∞)
    (f : E→ℝ) (s : ℝ)
    (hiK : Integrable f (normalizedVolume K))
    (hiB : Integrable f (normalizedVolume B))
    (hlo : ∀ x∈K\B, f x≤s) (hhi : ∀ x∈B\K, s≤f x) :
    (∫ x, f x ∂normalizedVolume K) ≤ (∫ x, f x ∂normalizedVolume B) := by
  have hiK' := normalizedVolume_integrableOn_of_integrable K hV₀ hVfin f hiK
  have hiB' := normalizedVolume_integrableOn_of_integrable B
    (hV.symm.trans_ne hV₀) (hV.symm.trans_ne hVfin) f hiB
  have hh := setIntegral_le_of_equal_measure_exchange (volume : Measure E)
    K B hK hB hV hVfin f s hiK' hiB' hlo hhi
  rw [integral_normalizedVolume_real,integral_normalizedVolume_real,
    show (volume : Measure E).real K=(volume : Measure E).real B from congrArg ENNReal.toReal hV]
  exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr measureReal_nonneg)

/-- Bounded Haar-uniform sets have the actual finite first and second norm
moments required by the negative-type variance identities. -/
theorem normalizedVolume_bounded_norm_moments (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hVol : (volume : Measure E) K≠0) :
    Integrable (fun x : E => ‖x‖) (normalizedVolume K) ∧
      Integrable (fun x : E => ‖x‖^2) (normalizedVolume K) := by
  let _ : IsProbabilityMeasure (normalizedVolume K) :=
    normalizedVolume_probability K hVol hb.measure_lt_top.ne
  refine ⟨(normalizedVolume_integrable_id K hK hb).norm,?_⟩
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  refine Integrable.of_bound (by fun_prop) (R^2) ?_
  filter_upwards [normalizedVolume_ae_mem K hK] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg x) (by simpa using mem_closedBall.mp (hR hx)) 2

/-- Actual pair-distance variance versus the actual radial second-moment
defect, under a local potential separating threshold. This is the
negative-type part of the sharp local variance argument; no radial
regularity theorem is assumed or inferred here. -/
theorem actual_variance_gap_of_potential_exchange
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hV : (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1))
    (hc : (∫ x : E, x ∂normalizedVolume K)=0)
    (c s : ℝ)
    (hlo : ∀ x∈K\closedBall (0:E) 1,
      VarianceCut.distancePotential (unitBallProb : Measure E) x-c*‖x‖^2≤s)
    (hhi : ∀ x∈closedBall (0:E) 1\K,
      s≤VarianceCut.distancePotential (unitBallProb : Measure E) x-c*‖x‖^2) :
    let α := normalizedVolume K
    let β := (unitBallProb : Measure E)
    let Mα := VarianceCut.innerSpaceMean α α
    let Mβ := VarianceCut.innerSpaceMean β β
    let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
    0≤G ∧ Mα-Mβ≤2*c*G ∧
      (VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β) ≥
        (2-2*c*(Mα+Mβ))*G := by
  dsimp only
  let α := normalizedVolume K
  let B := closedBall (0:E) 1
  let β := (unitBallProb : Measure E)
  let Mα := VarianceCut.innerSpaceMean α α
  let Mβ := VarianceCut.innerSpaceMean β β
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  let P := VarianceCut.distancePotential β
  let f := fun x : E => P x-c*‖x‖^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  have hBfin : (volume : Measure E) B≠∞ := measure_closedBall_lt_top.ne
  have hKvol : (volume : Measure E) K≠0 := hV.trans_ne hBvol
  have hKfin : (volume : Measure E) K≠∞ := hb.measure_lt_top.ne
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hKvol hKfin
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  have hβeq : normalizedVolume B = β := rfl
  obtain ⟨hα₁,hα₂⟩ := normalizedVolume_bounded_norm_moments K hK hb hKvol
  obtain ⟨hβ₁,hβ₂⟩ : Integrable (fun x : E => ‖x‖) β ∧ Integrable (fun x : E => ‖x‖^2) β := by
    rw [← hβeq]; exact normalizedVolume_bounded_norm_moments B hB isBounded_closedBall hBvol
  change Integrable (fun x : E => ‖x‖) α at hα₁
  change Integrable (fun x : E => ‖x‖^2) α at hα₂
  have hG : 0≤G := by
    have hEx := normalizedVolume_exchange_le B K hB hK hV.symm hBvol hBfin
      (fun x : E => ‖x‖^2) 1 (by rw [hβeq]; exact hβ₂) hα₂
      (fun x hx => by
        have hn : ‖x‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hx.1
        nlinarith [norm_nonneg x])
      (fun x hx => by
        have hn : 1<‖x‖ := by
          simpa only [dist_zero_right] using lt_of_not_ge (fun hh => hx.2 (mem_closedBall.mpr hh))
        nlinarith [norm_nonneg x])
    rw [hβeq] at hEx
    exact sub_nonneg.mpr hEx
  have hPα : Integrable P α := VarianceCut.integrable_distancePotential α β hα₁ hβ₁
  have hPβ : Integrable P β := VarianceCut.integrable_distancePotential β β hβ₁ hβ₁
  have hfα : Integrable f α := hPα.sub (hα₂.const_mul c)
  have hfβ : Integrable f β := hPβ.sub (hβ₂.const_mul c)
  have hEx := normalizedVolume_exchange_le K B hK hB hV hKvol hKfin f s hfα
      (by rw [hβeq];exact hfβ) hlo hhi
  rw [hβeq] at hEx
  change (∫ x : E, P x-c*‖x‖^2 ∂α) ≤ (∫ x : E, P x-c*‖x‖^2 ∂β) at hEx
  have hcα : Integrable (fun x : E => c*‖x‖^2) α := hα₂.const_mul c
  have hcβ : Integrable (fun x : E => c*‖x‖^2) β := hβ₂.const_mul c
  rw [integral_sub hPα hcα,integral_sub hPβ hcβ,integral_const_mul,integral_const_mul] at hEx
  have hPdiff : (∫ x : E, P x ∂α)-(∫ x : E, P x ∂β) ≤ c*G := by
    unfold G; linarith only [hEx]
  have hNeg := VarianceCut.distance_mean_deficit α β hα₁ hβ₁
  change Mα-Mβ≤2*((∫ x : E, P x ∂α)-(∫ x : E, P x ∂β)) at hNeg
  have hMean : Mα-Mβ≤2*c*G := by linarith only [hNeg,hPdiff]
  have hMα : 0≤Mα := integral_nonneg fun _ => norm_nonneg _
  have hMβ : 0≤Mβ := integral_nonneg fun _ => norm_nonneg _
  have hVα := VarianceCut.centered_pair_square α hα₁ hα₂ hc
  have hVβ := VarianceCut.centered_pair_square β hβ₁ hβ₂ unitBallProb_centroid_zero
  refine ⟨hG,hMean,?_⟩
  change ((∫ p : E×E, ‖p.1-p.2‖^2 ∂α.prod α)-Mα^2)-
    ((∫ p : E×E, ‖p.1-p.2‖^2 ∂β.prod β)-Mβ^2) ≥ (2-2*c*(Mα+Mβ))*G
  rw [hVα,hVβ]
  have hmul := mul_le_mul_of_nonneg_right hMean (add_nonneg hMα hMβ)
  unfold G at hmul ⊢
  nlinarith only [hmul]

#print axioms normalizedVolume_exchange_le
#print axioms actual_variance_gap_of_potential_exchange
end ConvexDistancePolar
