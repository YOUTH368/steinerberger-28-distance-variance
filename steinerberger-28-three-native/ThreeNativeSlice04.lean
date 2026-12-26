import ThreeNativeSlice03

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

open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem three_evariance_eq_extendedPairDistanceVariance (μ : Measure Space) [IsProbabilityMeasure μ] :
    evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = threeExtendedPairDistanceVariance μ := by
  classical
  have hM : AEStronglyMeasurable (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold threeExtendedPairDistanceVariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairDistanceVariance_nonneg_three (μ : Measure Space) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2) (μ.prod μ)) :
    0 ≤ pairDistanceVariance μ := by
  have hM : AEStronglyMeasurable (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = pairDistanceVariance μ from hEq]
  exact variance_nonneg _ _

theorem three_finite_volume_set_ball_extended_variance_eq_iff (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let r := (((volume : Measure Space).real S / (4*Real.pi/3)) ^ (1/3:ℝ))
    threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) =
      threeExtendedPairDistanceVariance (threeUniformOn S) ↔
    ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r := by
  classical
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
  have prob (a : Space) : IsProbabilityMeasure (threeUniformOn (ball a r)) :=
    threeUniformOn_probability _ (by rw [hvol]; exact hS0) (by rw [hvol]; exact hST)
  have hpairB (a : Space) : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn (ball a r)).prod (threeUniformOn (ball a r))) := by
    let _ := prob a
    apply three_pair_second_of_coordinate_second
    have hc : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
    exact ((hc.continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall).smul_measure
      (ENNReal.inv_ne_top.mpr (by rw [hvol]; exact hS0))
  let _ := prob 0
  let _ := threeUniformOn_probability S hS0 hST
  change threeExtendedPairDistanceVariance (threeUniformOn (ball 0 r)) =
      threeExtendedPairDistanceVariance (threeUniformOn S) ↔ _
  by_cases hpair : Integrable (fun p : Space × Space => ‖p.1-p.2‖^2)
      ((threeUniformOn S).prod (threeUniformOn S))
  · simp only [threeExtendedPairDistanceVariance, if_pos (hpairB 0), if_pos hpair]
    rw [ENNReal.ofReal_eq_ofReal_iff (pairDistanceVariance_nonneg_three _ (hpairB 0))
        (pairDistanceVariance_nonneg_three _ hpair)]
    exact three_finite_volume_set_ball_variance_eq_iff S hS hS0 hST hpair
  · constructor
    · simp [threeExtendedPairDistanceVariance, hpairB 0, hpair]
    · rintro ⟨a, ha⟩
      have hb := (threeUniformOn_ae_eq hS isOpen_ball.measurableSet
        (hvol a).symm hS0 hST).mpr ha
      exact False.elim (hpair (by rw [hb]; exact hpairB a))

end VarianceDThree
#print axioms VarianceDThree.three_evariance_eq_extendedPairDistanceVariance
#print axioms VarianceDThree.three_finite_volume_set_ball_extended_variance_eq_iff


open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem normalized_ball_three_variance_value :
    pairDistanceVariance normalizedBallThree = (174/1225 : ℝ) := by
  let hν := normalized_ball_three_centered_capped
  let _ : IsProbabilityMeasure normalizedBallThree := hν.probability
  have h₂ : (∫ x : Space, ‖x‖^2 ∂normalizedBallThree) = 3/5 := by
    rw [radial_moment_normalized_ball_three]
    norm_num
  have hm : innerSpaceMean normalizedBallThree normalizedBallThree = 36/35 :=
    normalized_ball_three_pair_mean
  unfold pairDistanceVariance
  rw [centered_pair_square _ hν.firstMoment hν.h₂ hν.centered, h₂, hm]
  norm_num

theorem three_ball_variance_value {r : ℝ} (hr : 0 < r) :
    pairDistanceVariance (threeUniformOn (ball (0:Space) r)) = (174/1225:ℝ)*r^2 := by
  let ν := threeUniformOn (ball (0:Space) r)
  let ν₁ := ((ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)).restrict (ball 0 1)
  have hvol := volume_three_ball hr
  have hν : ν = ((ENNReal.ofReal ((4*Real.pi/3)*r^3))⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    change threeUniformOn (ball 0 r) = _
    rw [threeUniformOn, hvol, Measure.restrict_smul]
  have hn : normalizedBallThree = ν₁ := by simp [normalizedBallThree, ν₁]
  have hmap : ν.map (fun z : Space => r⁻¹ • z) = normalizedBallThree := by
    rw [hν, hn]
    exact three_map_radius_to_unit_ball hr
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _
    (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hv := pairDistanceVariance_map_positive_smul ν (inv_pos.mpr hr)
  rw [hmap, normalized_ball_three_variance_value] at hv
  change pairDistanceVariance ν = _
  rw [inv_pow, inv_mul_eq_div] at hv
  have he := (div_eq_iff (pow_ne_zero 2 hr.ne')).mp hv.symm
  exact he

noncomputable def threeSharpVarianceCoefficient : ℝ :=
  (174/1225) * (3/(4*Real.pi))^(2/3:ℝ)

/-- The explicit sharp three-dimensional constant, with literal a.e. set equality,
for Mathlib's extended variance of the distance between two independent points. -/
theorem three_finite_volume_set_sharp_evariance (S : Set Space) (hS : MeasurableSet S)
    (hS0 : (volume : Measure Space) S ≠ 0) (hST : (volume : Measure Space) S ≠ ∞) :
    let v := (volume : Measure Space).real S
    let r := (v/(4*Real.pi/3))^(1/3:ℝ)
    let μ := threeUniformOn S
    let C := ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ))
    C ≤ evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) ∧
      (evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = C ↔
        ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r) := by
  classical
  let v := (volume : Measure Space).real S
  let r := (v/(4*Real.pi/3))^(1/3:ℝ)
  let μ := threeUniformOn S
  let ν := threeUniformOn (ball (0:Space) r)
  have hv : 0 < v := ENNReal.toReal_pos hS0 hST
  have hq : 0 < v/(4*Real.pi/3) := div_pos hv (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  let _ : IsProbabilityMeasure μ := threeUniformOn_probability S hS0 hST
  have hν0 : (volume : Measure Space) (ball 0 r) ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hνT : (volume : Measure Space) (ball 0 r) ≠ ∞ := measure_ball_lt_top.ne
  let _ : IsProbabilityMeasure ν := threeUniformOn_probability _ hν0 hνT
  have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hν0)
    have hc : Continuous (fun z : Space => ‖z‖^2) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hr₂ : r^2 = (3/(4*Real.pi))^(2/3:ℝ)*v^(2/3:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hq.le, show (1/3:ℝ)*(↑(2:ℕ):ℝ) = 2/3 by norm_num,
      show v/(4*Real.pi/3) = (3/(4*Real.pi))*v by
        field_simp [Real.pi_ne_zero],
      Real.mul_rpow (by positivity) hv.le]
  have hvalue : threeExtendedPairDistanceVariance ν =
      ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ)) := by
    simp only [threeExtendedPairDistanceVariance, if_pos (three_pair_second_of_coordinate_second hν₂)]
    rw [three_ball_variance_value hr, hr₂]
    unfold threeSharpVarianceCoefficient
    ring_nf
  let C := ENNReal.ofReal (threeSharpVarianceCoefficient * v^(2/3:ℝ))
  change C ≤ evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) ∧
    (evariance (fun p : Space × Space => ‖p.1-p.2‖) (μ.prod μ) = C ↔
      ∃ a : Space, S =ᵐ[(volume : Measure Space)] ball a r)
  have hc : threeExtendedPairDistanceVariance ν = C := hvalue
  rw [three_evariance_eq_extendedPairDistanceVariance μ, ← hc]
  exact ⟨three_finite_volume_set_ball_extended_variance S hS0 hST,
    Iff.trans eq_comm (three_finite_volume_set_ball_extended_variance_eq_iff S hS hS0 hST)⟩

end VarianceDThree
#print axioms VarianceDThree.normalized_ball_three_variance_value
#print axioms VarianceDThree.three_finite_volume_set_sharp_evariance

end NativeLow
