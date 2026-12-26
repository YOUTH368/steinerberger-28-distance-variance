import ThreeNativeSlice02

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
open MeasureTheory Set intervalIntegral
open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
open scoped ENNReal Pointwise

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section PlanarCenter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end PlanarCenter
end VarianceCut

#print axioms VarianceCut.center_capped_law
#print axioms VarianceCut.pairDistanceVariance_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

end VarianceCut
#print axioms VarianceCut.coordinate_second_moment_of_pair_second

namespace VarianceDThree
open VarianceCut
theorem three_map_radius_to_unit_cap {r : ℝ} (hr : 0 < r) :
    (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).map
      (fun z : Space => r⁻¹ • z)) =
     (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) := by
  rw [Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),
    finrank_space, inv_pow, inv_inv, abs_of_pos (pow_pos hr _), smul_smul]
  have hprod : (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ * ENNReal.ofReal (r^3) =
      (ENNReal.ofReal (4*Real.pi/3))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < (4*Real.pi/3)*r^3 by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (show 0 ≤ (4*Real.pi/3)*r^3 by positivity)),
      ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 4*Real.pi/3)]
    congr 1
    field_simp [hr.ne', Real.pi_ne_zero]
  rw [hprod]

theorem three_map_radius_to_unit_ball {r : ℝ} (hr : 0 < r) :
    ((((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict
      (ball 0 r)).map (fun z : Space => r⁻¹ • z)) =
     ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1) := by
  let g (z : Space) := r⁻¹ • z
  let ω := (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)
  let ω' := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' (ball (0:Space) 1) = ball (0:Space) r := by
    ext z
    change dist (g z) 0 < 1 ↔ dist z 0 < r
    rw [dist_zero_right, dist_zero_right]
    change ‖(r⁻¹:ℝ) • z‖ < 1 ↔ ‖z‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    constructor
    · intro h
      simpa only [one_mul] using (div_lt_iff₀ hr).mp h
    · intro h
      apply (div_lt_iff₀ hr).mpr
      simpa only [one_mul] using h
  change (ω.restrict (ball 0 r)).map g = ω'.restrict (ball 0 1)
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]
  rw [show ω.map g = ω' from three_map_radius_to_unit_cap hr]

theorem three_unit_ball_optimality
    {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    :
    let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : Space => -(∫ x : Space, x ∂α) + z) = ν) := by
  let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  let β := α.map (fun z : Space => -(∫ x : Space, x ∂α) + z)
  have hb : CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ β := center_capped_law hc h₂
  have hvariance : pairDistanceVariance β = pairDistanceVariance α :=
    pairDistanceVariance_map_add_left α _
  change pairDistanceVariance ν ≤ pairDistanceVariance α ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔ β = ν)
  by_cases hEq : β = ν
  · have hv : pairDistanceVariance ν = pairDistanceVariance α := by
      simpa only [hEq] using hvariance
    exact ⟨hv.le, fun _ => hEq, fun _ => hv⟩
  · have hνeq : normalizedBallThree = ν := by
      simp [normalizedBallThree, ν]
    have hlt := normalized_three_ball_strict_optimum hb (by rwa [hνeq])
    rw [hvariance, hνeq] at hlt
    exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hEq h).elim⟩

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem three_ball_radius_transfer
    (hcore : ∀ {α : Measure Space} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) →
      Integrable (fun z : Space => ‖z‖^2) α →
      let ν := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
      pairDistanceVariance ν ≤ pairDistanceVariance α ∧
        (pairDistanceVariance ν = pairDistanceVariance α ↔
          α.map (fun z : Space => -(∫ x : Space, x ∂α) + z) = ν))
    {r : ℝ} (hr : 0 < r) {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
    let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    let α₁ := α.map (fun z : Space => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) := by
  let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
  let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  let g (z : Space) := r⁻¹ • z
  let α₁ := α.map g
  have hmap : ν.map g = ν₁ := three_map_radius_to_unit_ball hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure α₁ := α.isProbabilityMeasure_map hg.aemeasurable
  let _ : IsProbabilityMeasure ν := by
    have hp := normalized_ball_three_probability.measure_univ
    have hν₁ : normalizedBallThree = ν₁ := by simp [normalizedBallThree, ν₁]
    rw [hν₁] at hp
    rw [← hmap, Measure.map_apply hg MeasurableSet.univ, preimage_univ] at hp
    exact ⟨hp⟩
  have hcap : α₁ ≤ (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space) :=
    (Measure.map_mono hc hg).trans_eq (three_map_radius_to_unit_cap hr)
  have h₂' : Integrable (fun z : Space => ‖z‖^2) α₁ :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr hr) h₂
  have hαv : pairDistanceVariance α₁ = r⁻¹^2 * pairDistanceVariance α :=
    pairDistanceVariance_map_positive_smul α (inv_pos.mpr hr)
  have hνv : pairDistanceVariance ν₁ = r⁻¹^2 * pairDistanceVariance ν := by
    rw [← hmap]
    exact pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  have hp : 0 < r⁻¹^2 := by positivity
  have opt := hcore hcap h₂'
  change (pairDistanceVariance ν₁ ≤ pairDistanceVariance α₁) ∧
    (pairDistanceVariance ν₁ = pairDistanceVariance α₁ ↔
      α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) at opt
  rw [hνv, hαv] at opt
  change (pairDistanceVariance ν ≤ pairDistanceVariance α) ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔
      α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁)
  refine ⟨le_of_mul_le_mul_left opt.1 hp, ?_⟩
  rw [← opt.2]
  exact ⟨fun h => congrArg (fun t : ℝ => r⁻¹^2*t) h, mul_left_cancel₀ hp.ne'⟩

end VarianceDThree
#print axioms VarianceDThree.three_ball_radius_transfer

namespace VarianceDThree
open VarianceCut
theorem three_ball_optimality_at_radius {r : ℝ} (hr : 0 < r) {α : Measure Space} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space))
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    let ν := ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)
    let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
    let α₁ := α.map (fun z : Space => r⁻¹ • z)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α₁.map (fun z : Space => -(∫ x : Space, x ∂α₁) + z) = ν₁) :=
  three_ball_radius_transfer (fun {_} [_] => three_unit_ball_optimality) hr hc h₂

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

noncomputable def threeUniformOn (S : Set Space) : Measure Space :=
  ((volume : Measure Space) S)⁻¹ • (volume : Measure Space).restrict S

theorem threeUniformOn_probability (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    IsProbabilityMeasure (threeUniformOn S) := by
  constructor
  rw [threeUniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hS0 hST

theorem three_uniform_set_to_radius
    (hcore : ∀ {r : ℝ}, 0 < r → ∀ {α : Measure Space} [IsProbabilityMeasure α],
      α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) →
      Integrable (fun z : Space => ‖z‖^2) α →
      pairDistanceVariance (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ •
        (volume : Measure Space)).restrict (ball 0 r)) ≤ pairDistanceVariance α)
    (S : Set Space) (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hS₂ : Integrable (fun z : Space => ‖z‖^2) ((volume : Measure Space).restrict S)) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      pairDistanceVariance (threeUniformOn S) := by
  let v := (volume : Measure Space) S
  let r := (v.toReal / (4*Real.pi/3)) ^ (1/3:ℝ)
  have h0 : 0 < v.toReal := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v.toReal / (4*Real.pi/3) := div_pos h0 (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal ((4*Real.pi/3)*r^3) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hdvol : (volume : Measure Space) (ball 0 r) = v := by
    exact (volume_three_ball hr).trans hVr
  let _ := threeUniformOn_probability S hS0 hST
  have hcap : threeUniformOn S ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) := by
    rw [threeUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : Space => ‖z‖^2) (threeUniformOn S) :=
    hS₂.smul_measure (ENNReal.inv_ne_top.mpr hS0)
  have h := hcore hr hcap h₂
  change pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
    pairDistanceVariance (threeUniformOn S)
  rwa [threeUniformOn, hdvol, ← hVr, ← Measure.restrict_smul]

end VarianceDThree

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

/-- The three-dimensional region result: every positive-finite-area region with a
finite pair-distance second moment has variance at least that of the equal-volume ball.
No boundedness or coordinate-moment hypothesis is imposed on the region. -/
theorem three_finite_volume_set_ball_variance (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      pairDistanceVariance (threeUniformOn S) := by
  let _ := threeUniformOn_probability S hS0 hST
  have hi := coordinate_second_moment_of_pair_second hpair
  unfold threeUniformOn at hi
  have hi' := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hST)
    (ENNReal.inv_ne_top.mpr hS0)).mp hi
  exact three_uniform_set_to_radius
    (fun {r} hr {α} [_] hc h₂ => (three_ball_optimality_at_radius (r := r) (α := α) hr hc h₂).1)
    S hS0 hST hi'

/-- Extended variance convention: if pair-distance squared is not integrable,
the variance functional is assigned the value ∞, rather than using the
totalized real-valued Bochner integral outside its finite-moment domain. -/
noncomputable def threeExtendedPairDistanceVariance (α : Measure Space) : ℝ≥0∞ := by
  classical
  exact if Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α)
    then ENNReal.ofReal (pairDistanceVariance α) else ∞

theorem three_pair_second_of_coordinate_second
    {α : Measure Space} [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α) :
    Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α) := by
  apply (((h₂.comp_fst α).const_mul (2:ℝ)).add
    ((h₂.comp_snd α).const_mul (2:ℝ))).mono' (by fun_prop)
  refine Filter.Eventually.of_forall (fun p => ?_)
  change ‖‖p.1-p.2‖^2‖ ≤ 2*‖p.1‖^2+2*‖p.2‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hz := norm_sub_le p.1 p.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ ‖p.1‖+‖p.2‖+‖p.1-p.2‖ by positivity), sq_nonneg (‖p.1‖-‖p.2‖)]

/-- Positive finite volume is enough for the three-dimensional region comparison when the
variance is extended by ∞ outside its finite-moment domain. -/
theorem three_finite_volume_set_ball_extended_variance (S : Set Space)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) ≤
      threeExtendedPairDistanceVariance (threeUniformOn S) := by
  classical
  let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hS0 hST) (by positivity)) _
  let B : Set Space := ball 0 r
  let ν := threeUniformOn B
  let α := threeUniformOn S
  change threeExtendedPairDistanceVariance ν ≤ threeExtendedPairDistanceVariance α
  by_cases hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (α.prod α)
  · have hB0 : (volume : Measure Space) B ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
    have hBT : (volume : Measure Space) B ≠ ∞ := measure_ball_lt_top.ne
    let _ : IsProbabilityMeasure ν := threeUniformOn_probability B hB0 hBT
    have hB₂ : Integrable (fun z : Space => ‖z‖^2) ((volume : Measure Space).restrict B) := by
      have hC : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
      exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := hB₂.smul_measure (ENNReal.inv_ne_top.mpr hB0)
    have hνp := three_pair_second_of_coordinate_second hν₂
    simp only [threeExtendedPairDistanceVariance, if_pos hνp, if_pos hpair]
    exact ENNReal.ofReal_le_ofReal (three_finite_volume_set_ball_variance S hS0 hST hpair)
  · simp [threeExtendedPairDistanceVariance, hpair]

end VarianceDThree
#print axioms VarianceDThree.three_finite_volume_set_ball_variance
#print axioms VarianceDThree.three_finite_volume_set_ball_extended_variance

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

end VarianceCut

namespace VarianceDThree
open VarianceCut
theorem threeUniformOn_ae_eq {S T : Set Space} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hv : (volume : Measure Space) S = volume T)
    (h0 : (volume : Measure Space) S ≠ 0) (ht : (volume : Measure Space) S ≠ ∞) :
    threeUniformOn S = threeUniformOn T ↔ S =ᵐ[(volume : Measure Space)] T := by
  unfold threeUniformOn
  rw [← hv, ← restrict_eq_restrict_measurable_iff hS hT]
  refine ⟨?_, fun e => by rw [e]⟩
  intro e
  have h := congrArg (fun (ν : Measure Space) => (volume S : ℝ≥0∞) • ν) e
  simpa only [smul_smul, ENNReal.mul_inv_cancel h0 ht, one_smul] using h

theorem threeUniformOn_ball_map_add_left (a : Space) (r : ℝ) :
    (threeUniformOn (ball 0 r)).map (fun z : Space => a + z) =
      threeUniformOn (ball a r) := by
  let g (z : Space) := a + z
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball a r = ball 0 r := by
    ext z
    change dist (a+z) a < r ↔ dist z 0 < r
    simp
  have hmap : (volume : Measure Space).map g = volume :=
    (measurePreserving_add_left volume a).map_eq
  have hvol : (volume : Measure Space) (ball a r) = volume (ball (0:Space) r) := by
    calc
      _ = ((volume : Measure Space).map g) (ball a r) := by rw [hmap]
      _ = _ := by rw [Measure.map_apply hg isOpen_ball.measurableSet, hpre]
  unfold threeUniformOn
  rw [hvol, Measure.map_smul]
  congr 1
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet),
    hmap]

end VarianceDThree
#print axioms VarianceDThree.threeUniformOn_ae_eq
#print axioms VarianceDThree.threeUniformOn_ball_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

/-- Equality at the three-dimensional optimum is precisely agreement almost everywhere
with a translated ball of the same volume, in the finite-moment case. -/
theorem three_finite_volume_set_ball_variance_eq_iff (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞)
    (hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    pairDistanceVariance (threeUniformOn (ball 0 r)) =
      pairDistanceVariance (threeUniformOn S) ↔
    ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r := by
  let v := (volume : Measure Space) S
  let r := (v.toReal / (4*Real.pi/3)) ^ (1/3:ℝ)
  have hq : 0 < v.toReal / (4*Real.pi/3) := div_pos (ENNReal.toReal_pos hS0 hST) (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hVr : ENNReal.ofReal ((4*Real.pi/3)*r^3) = v := by
    rw [hrv, ENNReal.ofReal_toReal hST]
  have hvol (a : Space) : (volume : Measure Space) (ball a r) = v := by
    rw [Measure.addHaar_ball_center volume a r]
    exact (volume_three_ball hr).trans hVr
  let α := threeUniformOn S
  let ν := threeUniformOn (ball 0 r)
  let g (z : Space) := r⁻¹ • z
  let h (z : Space) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hh : Measurable h := by unfold h; fun_prop
  let μ := α.map g
  let m : Space := ∫ x : Space, x ∂μ
  let _ : IsProbabilityMeasure α := threeUniformOn_probability S hS0 hST
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _
    (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hcap : α ≤ (ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space) := by
    change threeUniformOn S ≤ _
    rw [threeUniformOn, hVr]
    gcongr
    exact Measure.restrict_le_self
  have h₂ : Integrable (fun z : Space => ‖z‖^2) α := coordinate_second_moment_of_pair_second hpair
  have hν : ν = ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    change threeUniformOn (ball 0 r) = _
    rw [threeUniformOn, hvol, hVr, Measure.restrict_smul]
  have hu := three_map_radius_to_unit_ball hr
  change (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r)).map g = _ at hu
  rw [← hν] at hu
  have he := (three_ball_optimality_at_radius (r := r) hr hcap h₂).2
  change pairDistanceVariance
      (((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r))
        = pairDistanceVariance α ↔ μ.map (fun z : Space => -m + z) = _ at he
  rw [← hν, ← hu] at he
  have hcomp : h ∘ g = id := by
    funext z
    change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmap (ρ : Measure Space) : (ρ.map g).map h = ρ := by
    rw [Measure.map_map hh hg, hcomp, Measure.map_id]
  change pairDistanceVariance ν = pairDistanceVariance α ↔ _
  constructor
  · intro eq
    have eq' := he.mp eq
    let j (z : Space) := m + z
    let k (z : Space) := -m + z
    let t (z : Space) := r • m + z
    have hj : Measurable j := by unfold j; fun_prop
    have hk : Measurable k := by unfold k; fun_prop
    have ht : Measurable t := by unfold t; fun_prop
    have hcancel : j ∘ k = id := by funext z; simp [j, k, ← add_assoc]
    have hmove : h ∘ j = t ∘ h := by
      funext z
      change r • (m + z) = r • m + r • z
      exact smul_add r m z
    change μ.map k = ν.map g at eq'
    have hm : μ = (ν.map g).map j := by
      have q := congrArg (fun (ρ : Measure Space) => ρ.map j) eq'
      rwa [Measure.map_map hj hk, hcancel, Measure.map_id] at q
    have ha : α = ν.map t := by
      calc
        α = μ.map h := (hmap α).symm
        _ = ((ν.map g).map j).map h := congrArg (fun (ρ : Measure Space) => ρ.map h) hm
        _ = ((ν.map g).map h).map t := by
          rw [Measure.map_map hh hj, hmove, Measure.map_map ht hh]
        _ = ν.map t := by rw [hmap]
    have hb := threeUniformOn_ball_map_add_left (r • m) r
    change ν.map t = _ at hb
    rw [hb] at ha
    exact ⟨r • m, (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
      (hvol _).symm hS0 hST).mp ha⟩
  · rintro ⟨a, ha⟩
    have hm := (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
      (hvol a).symm hS0 hST).mpr ha
    have hb := threeUniformOn_ball_map_add_left a r
    rw [← hb] at hm
    rw [show α = ν.map (fun z : Space => a + z) from hm, pairDistanceVariance_map_add_left]

end VarianceDThree
#print axioms VarianceDThree.three_finite_volume_set_ball_variance_eq_iff

end NativeLow
