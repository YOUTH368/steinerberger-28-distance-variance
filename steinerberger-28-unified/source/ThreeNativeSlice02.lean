import ThreeNativeSlice01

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
#print axioms VarianceDThree.normalized_ball_three_pair_mean

namespace VarianceDThree

noncomputable def profile (r : ℝ) : ℝ :=
  if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r)

noncomputable def scaledCore (R r : ℝ) : ℝ :=
  3/4*R^4+r^2*R^2/2-r^4/20

noncomputable def scaledExcess (R r : ℝ) : ℝ :=
  if r ≤ R then 0 else (r-R)^4*(r+4*R)/(20*r)

theorem scaled_profile_exact {R : ℝ} (hR : 0 < R) (r : ℝ) :
    R^4 * profile (r/R) = scaledCore R r + scaledExcess R r := by
  by_cases h : r ≤ R
  · have h' : r/R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using h)
    rw [profile, if_pos h', scaledExcess, if_pos h, add_zero]
    unfold scaledCore
    field_simp
  · have h' : ¬ r/R ≤ 1 := by
      intro hb
      exact h (by simpa using (div_le_iff₀ hR).mp hb)
    have hr : 0 < r := hR.trans (lt_of_not_ge h)
    rw [profile, if_neg h', scaledExcess, if_neg h]
    unfold scaledCore
    field_simp
    ring

theorem scaledExcess_le_one {R : ℝ} (hR : 1 ≤ R) (r : ℝ) :
    scaledExcess R r ≤ scaledExcess 1 r := by
  by_cases h₁ : r ≤ 1
  · simp [scaledExcess, h₁, h₁.trans hR]
  · have hr : 0 < r := by linarith [lt_of_not_ge h₁]
    by_cases h₂ : r ≤ R
    · rw [scaledExcess, if_pos h₂, scaledExcess, if_neg h₁]
      positivity
    · rw [scaledExcess, if_neg h₂, scaledExcess, if_neg h₁]
      apply div_le_div_of_nonneg_right _ (by positivity)
      let u := r-R
      let v := R-1
      have hu : 0 ≤ u := by dsimp [u]; linarith [lt_of_not_ge h₂]
      have hv : 0 ≤ v := by dsimp [v]; linarith
      have he : (r-1)^4*(r+4*1) - (r-R)^4*(r+4*R) =
          10*u^3*v^2 + 10*u^2*v^3 + 5*u*v^4 + v^5 +
          20*u^3*v + 30*u^2*v^2 + 20*u*v^3 + 5*v^4 := by dsimp [u,v]; ring
      apply sub_nonneg.mp
      rw [he]
      positivity

noncomputable def shellA (R : ℝ) : ℝ := (3/4)*(R^4-1)/(R^3-1)
noncomputable def shellB (R : ℝ) : ℝ := (1/2)*(R^2-1)/(R^3-1)
noncomputable def shellProfile (R r : ℝ) : ℝ :=
  (R^4 * profile (r/R) - profile r)/(R^3-1)

theorem shell_den_pos {R : ℝ} (hR : 1 < R) : 0 < R^3-1 := by
  have h : (1:ℝ)^3 < R^3 := pow_lt_pow_left₀ hR zero_le_one (by decide)
  linarith

theorem shellProfile_upper {R : ℝ} (hR : 1 < R) (r : ℝ) :
    shellProfile R r ≤ shellA R + shellB R*r^2 := by
  have hp := shell_den_pos hR
  have h1 := scaled_profile_exact (R := 1) (by norm_num) r
  simp only [one_pow, one_mul, div_one] at h1
  have hh := scaledExcess_le_one hR.le r
  unfold shellProfile shellA shellB
  rw [scaled_profile_exact (zero_lt_one.trans hR), h1]
  unfold scaledCore
  rw [div_le_iff₀ hp]
  field_simp
  nlinarith

theorem shellProfile_one {R : ℝ} (hR : 1 < R) :
    shellProfile R 1 = shellA R + shellB R := by
  have h1 := scaled_profile_exact (R := 1) (by norm_num) 1
  simp only [one_pow, one_mul, div_one, scaledExcess, le_rfl, if_true, add_zero] at h1
  unfold shellProfile shellA shellB
  rw [scaled_profile_exact (zero_lt_one.trans hR), h1, scaledExcess, if_pos hR.le]
  unfold scaledCore
  ring

theorem shellA_le_self {R : ℝ} (hR : 1 < R) : shellA R ≤ R := by
  unfold shellA
  rw [div_le_iff₀ (shell_den_pos hR)]
  nlinarith [mul_nonneg (sq_nonneg (R-1)) (show 0 ≤ R^2+2*R+3 by positivity)]

theorem shellB_le_third {R : ℝ} (hR : 1 < R) : shellB R ≤ 1/3 := by
  unfold shellB
  rw [div_le_iff₀ (shell_den_pos hR)]
  nlinarith [mul_nonneg (sq_nonneg (R-1)) (show 0 ≤ 2*R+1 by positivity)]

end VarianceDThree
#print axioms VarianceDThree.shellProfile_upper
#print axioms VarianceDThree.shellProfile_one
#print axioms VarianceDThree.shellA_le_self
#print axioms VarianceDThree.shellB_le_third

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal Pointwise
namespace VarianceDThree

theorem volume_three_ball {R : ℝ} (hR : 0 < R) :
    (volume : Measure Space) (ball 0 R) = ENNReal.ofReal (4*Real.pi/3*R^3) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hR, finrank_space, volume_ball_three_unit,
    ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  congr 1
  ring

theorem raw_ball_potential_radius {R : ℝ} (hR : 0 < R) (x : Space) :
    (∫ y in ball (0:Space) R, ‖x-y‖) =
      (4*Real.pi/3) * R^4 * profile (‖x‖/R) := by
  have hz : R • ball (0:Space) 1 = ball 0 R := by
    rw [_root_.smul_ball hR.ne' (0:Space) 1, smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hsc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Space)
    (fun y : Space => ‖x-y‖) (ball (0:Space) 1) hR
  rw [hz, finrank_space, smul_eq_mul] at hsc
  have h₁ (z : Space) : ‖x-R • z‖ = R*‖(R⁻¹:ℝ) • x-z‖ := by
    calc
      _ = ‖R • ((R⁻¹:ℝ) • x-z)‖ := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have he : (∫ y : Space in ball 0 1, ‖x-R • y‖) =
      R * ∫ y : Space in ball 0 1, ‖(R⁻¹:ℝ) • x-y‖ := by
    simp_rw [h₁, MeasureTheory.integral_const_mul]
  change (∫ y : Space in ball 0 1, ‖x-R • y‖) =
    (R^3)⁻¹ * (∫ y : Space in ball 0 R, ‖x-y‖) at hsc
  rw [he] at hsc
  have hpot := normalized_ball_three_potential ((R⁻¹:ℝ) • x)
  change (∫ y : Space, ‖(R⁻¹:ℝ) • x-y‖ ∂normalizedBallThree) =
    profile ‖(R⁻¹:ℝ) • x‖ at hpot
  rw [normalizedBallThree, MeasureTheory.integral_smul_measure] at hpot
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity),
    smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul] at hpot
  calc
    _ = R^3 * ((R^3)⁻¹ * (∫ y : Space in ball 0 R, ‖x-y‖)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]
    _ = _ := by
      rw [← hsc, ← hpot]
      field_simp [Real.pi_ne_zero]

noncomputable def annulus (R : ℝ) : Set Space := ball 0 R \ ball 0 1

noncomputable def normalizedAnnulus (R : ℝ) : Measure Space :=
  (ENNReal.ofReal (4*Real.pi/3*(R^3-1)))⁻¹ • volume.restrict (annulus R)

theorem annulus_volume {R : ℝ} (hR : 1 < R) :
    (volume : Measure Space) (annulus R) = ENNReal.ofReal (4*Real.pi/3*(R^3-1)) := by
  unfold annulus
  rw [measure_sdiff (ball_subset_ball hR.le) isOpen_ball.measurableSet.nullMeasurableSet
    measure_ball_lt_top.ne, volume_three_ball (zero_lt_one.trans hR), volume_ball_three_unit,
    ← ENNReal.ofReal_sub (4*Real.pi/3*R^3) (q := 4*Real.pi/3) (by positivity)]
  congr 1
  ring

theorem normalized_annulus_probability {R : ℝ} (hR : 1 < R) :
    IsProbabilityMeasure (normalizedAnnulus R) := by
  constructor
  rw [normalizedAnnulus, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, annulus_volume hR]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (by positivity) (shell_den_pos hR))) ENNReal.ofReal_ne_top

theorem normalized_annulus_ae {R : ℝ} :
    ∀ᵐ y ∂normalizedAnnulus R, y ∈ annulus R := by
  rw [normalizedAnnulus, ← Measure.restrict_smul]
  have h₁ : MeasurableSet (ball (0:Space) R) := isOpen_ball.measurableSet
  have h₂ : MeasurableSet (ball (0:Space) 1) := isOpen_ball.measurableSet
  exact ae_restrict_mem (MeasurableSet.diff h₁ h₂)

theorem normalized_annulus_potential {R : ℝ} (hR : 1 < R) (x : Space) :
    (∫ y : Space, ‖x-y‖ ∂normalizedAnnulus R) = shellProfile R ‖x‖ := by
  have he : IntegrableOn (fun y : Space => ‖x-y‖) (ball 0 R) volume := by
    have hC : Continuous (fun y : Space => ‖x-y‖) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [normalizedAnnulus, MeasureTheory.integral_smul_measure, annulus,
    setIntegral_sdiff isOpen_ball.measurableSet he (ball_subset_ball hR.le),
    raw_ball_potential_radius (zero_lt_one.trans hR), raw_ball_potential_radius one_pos]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (show 0 ≤ 4*Real.pi/3*(R^3-1) from (mul_pos (by positivity) (shell_den_pos hR)).le),
    smul_eq_mul, one_pow, mul_one, div_one]
  unfold shellProfile
  field_simp [Real.pi_ne_zero]

end VarianceDThree
#print axioms VarianceDThree.normalized_annulus_potential

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem mean_upper_normalized_coordinate_second_three
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : (∫ z : Space, ‖z‖^2 ∂α) = 1) :
    innerSpaceMean α α ≤ 67/50 := by
  let R : ℝ := 1001/1000
  let ν := normalizedAnnulus R
  let P := distancePotential ν
  have hR : 1 < R := by norm_num [R]
  let _ : IsProbabilityMeasure ν := normalized_annulus_probability hR
  have hα₁ : Integrable (fun z : Space => ‖z‖) α := by
    apply ((integrable_const (1:ℝ)).add h₂).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖z‖‖ ≤ 1+‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hyIn {z : Space} (hz : z ∈ annulus R) : ‖z‖ < R := by
    simpa only [mem_ball, dist_zero_right] using hz.1
  have hyOut {z : Space} (hz : z ∈ annulus R) : 1 ≤ ‖z‖ :=
    le_of_not_gt (fun h => hz.2 (by simpa only [mem_ball, dist_zero_right] using h))
  have hν₁ : Integrable (fun z : Space => ‖z‖) ν := by
    apply (integrable_const R).mono' (by fun_prop)
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hyIn hz).le
  have hP (x : Space) : P x = shellProfile R ‖x‖ := normalized_annulus_potential hR x
  have hP1 : P (axis 1) = shellA R+shellB R := by
    rw [hP, norm_axis, abs_one, shellProfile_one hR]
  have hb (z : Space) : P z ≤ shellA R+shellB R*‖z‖^2 := by
    rw [hP]; exact shellProfile_upper hR _
  have hUpper : (∫ z : Space, P z ∂α) ≤ shellA R+shellB R := by
    have hh := integral_mono_ae (integrable_distancePotential α ν hα₁ hν₁)
      ((integrable_const (shellA R)).add (h₂.const_mul (shellB R)))
      (Filter.Eventually.of_forall hb)
    change (∫ z : Space, P z ∂α) ≤ ∫ z : Space, shellA R + shellB R * ‖z‖^2 ∂α at hh
    rw [MeasureTheory.integral_add (integrable_const _) (h₂.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, probReal_univ, one_smul, hA, mul_one] at hh
    exact hh
  have hLowerAE : ∀ᵐ z ∂ν, shellA R+shellB R-(R-1) ≤ P z := by
    filter_upwards [normalized_annulus_ae (R := R)] with z hz
    have hnorm : ‖z‖-1 ≤ R-1 := by linarith [hyIn hz]
    have hds : dist (axis 1) (axis ‖z‖) = ‖z‖-1 := by
      rw [dist_eq_norm]
      change ‖axis 1-toSpace (0,‖z‖)‖ = ‖z‖-1
      rw [norm_axis_sub_toSpace]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hyOut hz)), neg_sub]
    have hLip := (potential_lipschitz ν hν₁).dist_le_mul (axis 1) (axis ‖z‖)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hds] at hLip
    change |P (axis 1)-P (axis ‖z‖)| ≤ ‖z‖-1 at hLip
    have hEq : P (axis ‖z‖) = P z := by
      rw [hP, hP, norm_axis, abs_of_nonneg (norm_nonneg _)]
    rw [hEq, hP1] at hLip
    linarith [le_abs_self (shellA R + shellB R - P z)]
  have hLower : shellA R+shellB R-(R-1) ≤ (∫ z : Space, P z ∂ν) := by
    have hi := integral_mono_ae (integrable_const _) (integrable_distancePotential ν ν hν₁ hν₁) hLowerAE
    rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hi
    exact hi
  have hdef := distance_mean_deficit α ν hα₁ hν₁
  rw [← potential_integral ν ν hν₁ hν₁] at hdef
  change innerSpaceMean α α - (∫ z : Space, P z ∂ν) ≤
    2 * ((∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν)) at hdef
  have hfin : innerSpaceMean α α ≤ R+1/3+(R-1) := by
    calc
      innerSpaceMean α α ≤
          2*(∫ z : Space, P z ∂α) - (∫ z : Space, P z ∂ν) := by linarith only [hdef]
      _ ≤ shellA R + shellB R + (R-1) := by linarith only [hUpper,hLower]
      _ ≤ R+1/3+(R-1) := add_le_add (add_le_add (shellA_le_self hR) (shellB_le_third hR)) le_rfl
  exact hfin.trans (by norm_num [R])

theorem innerSpaceMean_map_positive_smul (α : Measure Space) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    innerSpaceMean (α.map (fun z : Space => t • z)) (α.map (fun z : Space => t • z)) =
      t*innerSpaceMean α α := by
  let g (z : Space) := t • z
  have hg : Measurable g := by unfold g; fun_prop
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  change innerSpaceMean (α.map g) (α.map g) = _
  unfold innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop)]
  have hdist (p : Space × Space) : ‖g p.1-g p.2‖ = t*‖p.1-p.2‖ := by
    change ‖t • p.1-t • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change (∫ p : Space × Space, ‖g p.1-g p.2‖ ∂α.prod α) = _
  simp_rw [hdist, MeasureTheory.integral_const_mul]

theorem three_mean_square_upper
    (α : Measure Space) [IsProbabilityMeasure α]
    (h₂ : Integrable (fun z : Space => ‖z‖^2) α)
    (hA : 0 < ∫ z : Space, ‖z‖^2 ∂α) :
    (innerSpaceMean α α)^2 ≤ (9/5)*(∫ z : Space, ‖z‖^2 ∂α) := by
  let a := ∫ z : Space, ‖z‖^2 ∂α
  let t := Real.sqrt a
  let g (z : Space) := t⁻¹ • z
  let β := α.map g
  have ht : 0 < t := Real.sqrt_pos.2 hA
  have hsq : t^2 = a := Real.sq_sqrt hA.le
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure β := α.isProbabilityMeasure_map hg.aemeasurable
  have hb₂ : Integrable (fun z : Space => ‖z‖^2) β :=
    finite_second_moment_map_positive_smul α (inv_pos.mpr ht) h₂
  have hbA : (∫ z : Space, ‖z‖^2 ∂β) = 1 := by
    rw [show β = α.map g from rfl, integral_map hg.aemeasurable (by fun_prop)]
    change (∫ z : Space, ‖t⁻¹ • z‖^2 ∂α) = _
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), mul_pow,
      MeasureTheory.integral_const_mul, inv_pow]
    change (t^2)⁻¹ * a = 1
    rw [← hsq]
    exact inv_mul_cancel₀ (pow_ne_zero _ ht.ne')
  have hm := mean_upper_normalized_coordinate_second_three β hb₂ hbA
  rw [show innerSpaceMean β β = t⁻¹*innerSpaceMean α α from
    innerSpaceMean_map_positive_smul α (inv_pos.mpr ht), ← div_eq_inv_mul] at hm
  have h := (div_le_iff₀ ht).mp hm
  have hm0 : 0 ≤ innerSpaceMean α α := integral_nonneg (fun _ => norm_nonneg _)
  have hm' : (innerSpaceMean α α)^2 ≤ ((67/50)*t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (67/50)*t+innerSpaceMean α α by positivity)]
  rw [mul_pow, hsq] at hm'
  nlinarith

end VarianceDThree
#print axioms VarianceDThree.three_mean_square_upper

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree
open VarianceCut

theorem profile_score_compare (r : ℝ) (hr : 0 ≤ r) :
    (r ≤ 1 → (9/10:ℝ)*r^2-2*profile r ≤ -3/2) ∧
    (1 ≤ r → -3/2 ≤ (9/10:ℝ)*r^2-2*profile r) := by
  constructor
  · intro h
    rw [profile, if_pos h]
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r^2 by nlinarith)]
  · intro h
    rcases h.eq_or_lt with he | hh
    · subst r; norm_num [profile]
    · rw [profile, if_neg (not_le_of_gt hh)]
      have h0 : 0 < r := zero_lt_one.trans hh
      have he : r*((9/10:ℝ)*r^2-2*(r+1/(5*r))+3/2) =
           (r-1)*((9/10)*(r-1)^2+(7/10)*(r-1)+1/5) := by
        field_simp
        ring
      have hp : 0 ≤ (r-1)*((9/10)*(r-1)^2+(7/10)*(r-1)+1/5) := by
        have hz : 0 ≤ r-1 := sub_nonneg.mpr hh.le
        positivity
      rw [← he] at hp
      have hq : 0 ≤ (9/10:ℝ)*r^2-2*(r+1/(5*r))+3/2 :=
        (mul_le_mul_iff_of_pos_left h0).mp (by simpa only [mul_zero] using hp)
      linarith

theorem normalized_ball_three_centered_capped :
    CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ normalizedBallThree := by
  let ν := normalizedBallThree
  let _ : IsProbabilityMeasure ν := normalized_ball_three_probability
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [normalizedBallThree, ← Measure.restrict_smul]
    exact Measure.restrict_le_self
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_ball_three_ae_unit] with x hx
    change ‖‖x‖^2‖ ≤ 1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith [norm_nonneg x]
  · let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hEq : ν.map L = ν := normalized_ball_three_invariant L
    have hMap := integral_map (μ := ν) (f := (fun z : Space => z)) L.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hEq] at hMap
    change (∫ z : Space, z ∂ν) = (∫ z : Space, -z ∂ν) at hMap
    rw [MeasureTheory.integral_neg] at hMap
    have hsum : (∫ z : Space, z ∂ν) + (∫ z : Space, z ∂ν) = 0 := by
      nth_rw 2 [hMap]
      exact add_neg_cancel _
    have hz : (2:ℝ) • (∫ z : Space, z ∂ν) = 0 := by simpa only [two_smul] using hsum
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem normalized_three_ball_strict_optimum
    {α : Measure Space} (hα : CenteredCappedLaw (ENNReal.ofReal (4*Real.pi/3))⁻¹ α)
    (hne : α ≠ normalizedBallThree) :
    pairDistanceVariance normalizedBallThree < pairDistanceVariance α := by
  let ν := normalizedBallThree
  let ω := (ENNReal.ofReal (4*Real.pi/3))⁻¹ • (volume : Measure Space)
  let B := ball (0:Space) 1
  let A : ℝ := ∫ z : Space, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let P := distancePotential ν
  let hν := normalized_ball_three_centered_capped
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  have hB : ν = ω.restrict B := by simp [ν, ω, B, normalizedBallThree]
  let _ : IsProbabilityMeasure (ω.restrict B) := hB ▸ hν.probability
  have hν₂ : Integrable (fun z : Space => ‖z‖^2) ν := hν.h₂
  have hs : (∫ z : Space, ‖z‖^2 ∂ν) = 3/5 := by
    change (∫ z : Space, ‖z‖^2 ∂normalizedBallThree) = 3/5
    rw [radial_moment_normalized_ball_three]
    norm_num
  have hm : innerSpaceMean ν ν = 36/35 := normalized_ball_three_pair_mean
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hA : 3/5 ≤ A := by
    have h := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
        (fun x : Space => ‖x‖^2) 1 hα.h₂ (hB ▸ hν₂)
        (fun z hz => by
          have hh : ‖z‖ < 1 := by simpa only [B, mem_ball, dist_zero_right] using hz
          nlinarith [norm_nonneg z])
        (fun z hz => by
          have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B, mem_ball, dist_zero_right] using h))
          nlinarith)
    rwa [← hB, hs] at h
  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hScore (z : Space) : P z = profile ‖z‖ := normalized_ball_three_potential z
  have hPN : Integrable (fun z : Space => (9/10:ℝ)*‖z‖^2-2*P z) (ω.restrict B) := by
    rw [← hB]
    exact (hν₂.const_mul _).sub (hpN.const_mul _)
  have hlin := capped_integral_ge_restrict_of_threshold B isOpen_ball.measurableSet hα.cap
    (fun z : Space => (9/10:ℝ)*‖z‖^2 - 2 * P z) (-3/2)
    ((hα.h₂.const_mul (9/10:ℝ)).sub (hpA.const_mul 2))
    hPN
    (fun z hz => by
      rw [hScore]
      have hh : ‖z‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hz
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).1 hh.le)
    (fun z hz => by
      rw [hScore]
      have hh : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hz (by simpa only [B,mem_ball,dist_zero_right] using h))
      exact (profile_score_compare ‖z‖ (norm_nonneg z)).2 hh)
  rw [← hB, MeasureTheory.integral_sub (hν₂.const_mul _) (hpN.const_mul _),
    MeasureTheory.integral_sub (hα.h₂.const_mul _) (hpA.const_mul _)] at hlin
  simp only [MeasureTheory.integral_const_mul, hs] at hlin
  have hd := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  have hdef : M-(36/35) < (9/10)*(A-3/5) := by
    rw [hm] at hd
    change M - 36/35 < _ at hd
    change (9/10)*(3/5)-2*(∫ z : Space, P z ∂ν) ≤
      (9/10)*A-2*(∫ z : Space, P z ∂α) at hlin
    linarith
  change pairDistanceVariance ν < pairDistanceVariance α
  unfold pairDistanceVariance
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered,
    centered_pair_square α hα.firstMoment hα.h₂ hα.centered, hs, hm]
  change 2*(3/5)-(36/35:ℝ)^2 < 2*A-M^2
  by_cases hlo : M+(36/35) ≤ (20/9:ℝ)
  · have hplus : 0 < M+36/35 := by linarith
    have hmul := mul_lt_mul_of_pos_right hdef hplus
    nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hlo)]
  · have hhi : 20/9-(36/35:ℝ) < M := by linarith
    have hG : M^2 ≤ (9/5)*A := three_mean_square_upper α hα.h₂ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/5) hA)
    have hsq : (20/9-(36/35:ℝ))^2 < M^2 := by nlinarith
    nlinarith only [hG, hsq]

end VarianceDThree
#print axioms VarianceDThree.normalized_three_ball_strict_optimum

end NativeLow
