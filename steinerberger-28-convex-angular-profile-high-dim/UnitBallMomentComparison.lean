/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import RadialLawFubini
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def UnitBallMomentVarianceComparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hα : Integrable (fun z : E => ‖z‖) α)
    (_hβ : Integrable (fun z : E => ‖z‖) β)
    (_hα₂ : Integrable (fun z : E => ‖z‖^2) α)
    (_hβ₂ : Integrable (fun z : E => ‖z‖^2) β)
    (_hαc : (∫ z : E, z ∂α) = 0)
    (_hβc : (∫ z : E, z ∂β) = 0)
    (_hrot : ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β)
    (_hs0 : ∀ᵐ s ∂ν, 0 ≤ s) (_hsI : Integrable (fun s : ℝ => s) ν)
    (_hmpos : 0 < ∫ s, s ∂ν)
    (_hLaw : RadiusLawFubini.RadiusLaw α (unitBallProb : Measure E) ν)
    (_hmap : β = (unitBallProb : Measure E).map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x)),
    (∫ s,s ∂ν)*pairDistanceVariance (unitBallProb : Measure E) ≤ pairDistanceVariance α

/-- Preserve the second-moment factor in the centered star-body comparison. -/
theorem centered_starBody_variance_secondMoment_ball_comparison
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hd : 0 < Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0) (hAnalytic : UnitBallMomentVarianceComparison E)
    (hcenter : (∫ x : E, x ∂(((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K)) = 0) :
    let v := (unitBallProb : Measure E) K
    let r := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
    let α := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
    let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
      (volume : Measure E).restrict (closedBall (0 : E) r)
    (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
      pairDistanceVariance γ * (∫ x : E, ‖x‖^2 ∂α) ≤
        pairDistanceVariance α * (∫ x : E, ‖x‖^2 ∂γ) := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let v := η K
  let d := (Module.finrank ℝ E : ℝ)
  let k := v.toReal ^ (2 / d)
  let r := v.toReal ^ (1 / d)
  let α := v⁻¹ • η.restrict K
  let α' := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
  let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
    (volume : Measure E).restrict (closedBall (0 : E) r)
  change (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
    pairDistanceVariance γ * (∫ x : E, ‖x‖^2 ∂α') ≤
      pairDistanceVariance α' * (∫ x : E, ‖x‖^2 ∂γ)
  have hdN : 0 < Module.finrank ℝ E := by omega
  have hdR : 0 < d := by
    change 0 < (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdN
  obtain ⟨hv0, hnorm⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  have hαeq : α = α' := hnorm
  have hαc : (∫ x : E, x ∂α) = 0 := by rw [hαeq]; exact hcenter
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η K)
  have hk : 0 < k := Real.rpow_pos_of_pos hv _
  obtain ⟨ν,hν,hα,hlaw,hs,hsI,hmpos,_,_,_⟩ :=
    starBody_exists_squared_scale K hK h0 hstar hsub hdN hv0
  let _ : IsProbabilityMeasure α := hα
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨hα1,hα2⟩ := finite_moments_of_unitBall_restriction η α K hK.measurableSet hsub v⁻¹ rfl
  let t := Real.sqrt (∫ s,s ∂ν)
  let β := η.map (fun x : E => t • x)
  obtain ⟨hβ,hβ1,hβ2,hβc,hβrot⟩ := unitBallProb_dilation_data (E := E) t (Real.sqrt_pos.mpr hmpos)
  let _ : IsProbabilityMeasure β := hβ
  have hmiddle : (∫ s, s ∂ν) * pairDistanceVariance η ≤ pairDistanceVariance α :=
    hAnalytic α β ν hα1 hβ1 hα2 hβ2 hαc hβc
      hβrot (hs.mono fun _ hs' => hs'.1.le) hsI hmpos hlaw rfl
  have hr : Real.sqrt k = r := by
    dsimp only [k,r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    congr 1
    field_simp [hdR.ne']
  have hrpos : 0 < r := hr ▸ Real.sqrt_pos.mpr hk
  have hVolEq : (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K := by
    have hscale := (relative_volume_matching_scale (Module.finrank ℝ E) hdN v.toReal hv).2.2
    change (Real.sqrt k) ^ Module.finrank ℝ E = v.toReal at hscale
    rw [hr] at hscale
    have hvolunit : (volume : Measure E) (closedBall (0 : E) 1) ≠ 0 :=
      (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
    have hrel : η K =
        (volume : Measure E) K / (volume : Measure E) (closedBall (0 : E) 1) :=
      unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub
    rw [Measure.addHaar_closedBall' (volume : Measure E) (0 : E) hrpos.le,
      hscale, ENNReal.ofReal_toReal (measure_ne_top η K), hrel, div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel hvolunit measure_closedBall_lt_top.ne, mul_one]
  have hγ : η.map (fun x : E => Real.sqrt k • x) = γ := by
    rw [hr]
    exact map_smul_unitBallProb r hrpos
  let m := ∫ s : ℝ, s ∂ν
  let Q := ∫ x : E, ‖x‖^2 ∂η
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hαQ : (∫ x : E, ‖x‖^2 ∂α') = m*Q := by
    rw [← hαeq]
    exact RadiusLawFubini.radial_law_second_moment α η ν (hs.mono fun _ hs' => hs'.1.le) hlaw
  have hγQ : (∫ x : E, ‖x‖^2 ∂γ) = k*Q := by
    rw [← hγ,integral_map (by fun_prop : Measurable (fun x : E => Real.sqrt k • x)).aemeasurable (by fun_prop)]
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hk.le]
    rw [integral_const_mul]
  have hγV : pairDistanceVariance γ = k*pairDistanceVariance η := by
    rw [← hγ]
    simpa only [zero_add, Real.sq_sqrt hk.le] using
      pairDistanceVariance_map_affinity η (0 : E) (Real.sqrt k) (Real.sqrt_pos.2 hk)
  rw [hαeq] at hmiddle
  refine ⟨hVolEq,?_⟩
  rw [hαQ,hγQ,hγV]
  calc
    _ = (m*pairDistanceVariance η)*(k*Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmiddle (mul_nonneg hk.le hQ0)


#print axioms centered_starBody_variance_secondMoment_ball_comparison
end ConvexDistancePolar


