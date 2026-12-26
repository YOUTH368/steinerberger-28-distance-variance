import FourNativeSlice09

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set intervalIntegral Metric
open scoped ENNReal Pointwise
open MeasureTheory Set
open scoped BigOperators
open scoped ENNReal NNReal
open Filter
open scoped Topology
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
open scoped Laplacian Topology ENNReal
open MeasureTheory Set Metric Filter intervalIntegral
open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace ENNReal
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology Laplacian
open MeasureTheory Set Filter Metric
open scoped Laplacian Topology

namespace VarianceDFour
theorem comparison_excludes_using_high_mean_case {m M A δ v : ℝ}
    (hm : 0 < m) (hmu : m ≤ meanU) (hAl : slopeL ≤ A) (hAu : A ≤ slopeU)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)))
    (hHigh : 2/beta-m < M → 4/3-m^2 < v)
    (hBase : M-m < A*δ)
    (hRefined : 638/10000 < δ → M-m < beta*δ) :
    4/3-m^2 < v := by
  obtain ⟨_,hAl0,hb0,_,hPos,hδ0,_,_,_,_,_⟩ := rational_certificate
  have ha : 0 < A := hAl0.trans_le hAl
  have hAu0 := ha.trans_le hAu
  have hsum : 0 < M+m := add_pos_of_nonneg_of_pos hM hm
  by_cases hM0 : M+m ≤ 2/A
  · have h1 := mul_lt_mul_of_pos_right hBase hsum
    have h2 := mul_le_mul_of_nonneg_left hM0 (mul_pos ha hδ).le
    have h3 : (A*δ)*(2/A) = 2*δ := by field_simp [ha.ne']
    linarith [h1.trans_le (h2.trans_eq h3)]
  · have hgap : 2/slopeU-2*meanU < M-m := by
      have hrecip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ha hAu
      linarith [lt_of_not_ge hM0]
    have hδlarge : 638/10000 < δ := by
      have hAU := mul_le_mul_of_nonneg_right hAu hδ.le
      have hlt := hgap.trans (hBase.trans_le hAU)
      have hdiv := (div_lt_iff₀ hAu0).2 (by simpa only [mul_comm slopeU δ] using hlt)
      exact hδ0.trans hdiv
    by_cases hM1 : M+m ≤ 2/beta
    · have h1 := mul_lt_mul_of_pos_right (hRefined hδlarge) hsum
      have h2 := mul_le_mul_of_nonneg_left hM1 (mul_pos hb0 hδ).le
      have h3 : (beta*δ)*(2/beta) = 2*δ := by field_simp [hb0.ne']
      linarith [h1.trans_le (h2.trans_eq h3)]
    · exact hHigh (by linarith [lt_of_not_ge hM1])


theorem relaxed_high_mean_inequality {m M v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU)
    (hM : 2/beta-m < M)
    (hv : (2/(13582/10000:ℝ)^2-1)*M^2 ≤ v) :
    4/3-m^2 < v := by
  obtain ⟨hm0,_,_,_,_,_,_,_,hT,_,hBall⟩ := rational_certificate
  have hC : 0 < 2/(13582/10000:ℝ)^2-1 := by norm_num
  have hMM : 2/beta-meanU < M := by linarith
  have hsM := pow_lt_pow_left₀ hMM hT.le (by decide : (2:ℕ) ≠ 0)
  have hsm := pow_le_pow_left₀ hm0.le hml 2
  have hSC := mul_lt_mul_of_pos_left hsM hC
  have hNum : 1155/10000 <
      (2/(13582/10000:ℝ)^2-1)*(2/beta-meanU)^2 := by
    norm_num [beta,meanU,piL]
  linarith

theorem refined_mean_gap_adequate {δ : ℝ} (hδ : 638/10000 < δ) :
      (46/10000)*δ < (1/32)*(δ/4-1/192) := by linarith
end VarianceDFour

open MeasureTheory Set Metric
namespace VarianceDFour
open VarianceCut VarianceKernelAverage

theorem ballProfileFour_zero : ballProfileFour 0 = 4/5 := by
  unfold ballProfileFour kernelAverage
  simp only [Real.sqrt_zero,zero_smul,zero_sub,norm_neg]
  have h := radial_moment_normalized_ball_four 1
  norm_num at h
  exact h

theorem ballProfileFour_one : ballProfileFour 1 = 2048/(525*Real.pi) := by
  unfold ballProfileFour kernelAverage
  simp only [Real.sqrt_one,one_smul]
  exact normalized_ball_four_boundary_profile

theorem normalized_ball_four_variance_value :
    pairDistanceVariance normalizedBallFour = 4/3-(16384/(4725*Real.pi))^2 := by
  let h := normalizedBallFour_centered_capped
  let _ := h.probability
  unfold pairDistanceVariance
  rw [centered_pair_square _ h.firstMoment h.h₂ h.centered]
  have hQ := radial_moment_normalized_ball_four 2
  norm_num at hQ
  have hM : innerSpaceMean normalizedBallFour normalizedBallFour = 16384/(4725*Real.pi) :=
    normalized_ball_four_pair_mean
  rw [hQ,hM]
  ring

theorem normalized_ball_four_unique_centered_minimizer
    (μ : Measure Space) (hμ : CenteredCappedLaw capFour μ) :
    pairDistanceVariance normalizedBallFour ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance normalizedBallFour ↔ μ = normalizedBallFour) := by
  by_cases heq : μ=normalizedBallFour
  · simp [heq]
  have hν := normalizedBallFour_centered_capped
  let _ := hν.probability
  let _ := hμ.probability
  let _ := normalized_sphere_four_probability
  let m : ℝ := 16384/(4725*Real.pi)
  let M := innerSpaceMean μ μ
  let r := ∫ x : Space, ‖x‖^2 ∂μ
  let δ := r-2/3
  let A := 2*(ballProfileFour 1-ballProfileFour 0)
  let v := pairDistanceVariance μ
  have hm : innerSpaceMean normalizedBallFour normalizedBallFour = m :=
    normalized_ball_four_pair_mean
  have hm0 : 0 < m := by unfold m; positivity
  have hM0 : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hA : A = (9/4)*m-8/5 := by
    unfold A m
    rw [ballProfileFour_one,ballProfileFour_zero]
    ring
  have hml : meanL ≤ m := by
    unfold meanL m piU
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h := Real.pi_lt_d4
    linarith
  have hmu : m ≤ meanU := by
    unfold meanU m piL
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have h := Real.pi_gt_d6
    linarith
  have hAl : slopeL ≤ A := by rw [hA]; unfold slopeL; linarith
  have hAu : A ≤ slopeU := by rw [hA]; unfold slopeU; linarith
  have hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)) := by
    unfold v pairDistanceVariance
    rw [centered_pair_square μ hμ.firstMoment hμ.h₂ hμ.centered]
    change 2*r-M^2 = _
    unfold δ
    ring
  have hcmp := absolute_competing_law_mean_deficit_four μ hμ heq ballProfileFour
    ballProfileFour_represents ballProfileFour_concave ballProfileFour_quantitative
  change 0 < δ ∧ M-innerSpaceMean normalizedBallFour normalizedBallFour < A*δ ∧
    M-innerSpaceMean normalizedBallFour normalizedBallFour < A*δ-(1/32)*(δ/4-1/192) at hcmp
  rw [hm] at hcmp
  obtain ⟨hδ,hBase,hRef⟩ := hcmp
  have hr : 0 < r := by dsimp [δ] at hδ; linarith
  have hSph := variance_lower_from_sphere_reference (by rw [finrank_space]) μ normalizedSphereFour
    hμ.firstMoment hμ.h₂ hμ.centered hr normalized_sphere_four_invariant
    normalized_sphere_four_ae_unit
    (by norm_num : (0:ℝ) < 13582/10000) normalized_sphere_four_pair_mean_bound.le
  change (2/(13582/10000:ℝ)^2-1)*M^2 ≤ v at hSph
  have hMil (hδbig : 638/10000 < δ) : M-m < beta*δ := by
    obtain ⟨_,_,_,_,_,_,_,hnum,_,_,_⟩ := rational_certificate
    have hh := refined_mean_gap_adequate hδbig
    have hbound : (A-46/10000)*δ < beta*δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ
    nlinarith
  have hv := comparison_excludes_using_high_mean_case hm0 hmu hAl hAu hM0 hδ hEq
    (fun hmhi => relaxed_high_mean_inequality hml hmu hmhi hSph) hBase hMil
  have hlt : pairDistanceVariance normalizedBallFour < pairDistanceVariance μ := by
    rw [normalized_ball_four_variance_value]
    exact hv
  exact ⟨hlt.le,⟨fun h => False.elim ((ne_of_lt hlt) h.symm),
    fun h => False.elim (heq h)⟩⟩

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_unique_centered_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
open VarianceCut
theorem volume_four_ball_pos {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (r^4)*ENNReal.ofReal (Real.pi^2/2) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_space, volume_four_ball_unit]

theorem normalized_four_dilate_map {r : ℝ} (hr : 0 < r) :
    normalizedBallFour.map (fun x : Space => r • x) =
      (ENNReal.ofReal (r^4)⁻¹) • ((capFour • (volume : Measure Space)).restrict (ball 0 r)) := by
  let g (x : Space) := r • x
  let ω := capFour • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball (0:Space) r = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr).mpr h
  have hscale : ω.map g = (ENNReal.ofReal (r^4)⁻¹) • ω := by
    unfold ω g
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_comm]
  rw [normalized_ball_four_as_restrict]
  change (ω.restrict (ball 0 1)).map g = _
  rw [← Measure.restrict_smul, ← hscale]
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]

theorem ballLaw_four_dilate_centeredCap {c : ℝ≥0∞} {α : Measure Space}
    (hα : CenteredCappedLaw c α) {r : ℝ} (hr : 0 < r) :
    CenteredCappedLaw (c*(ENNReal.ofReal (r^4))⁻¹) (α.map (fun x : Space => r • x)) := by
  let _ := hα.probability
  let g (x : Space) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  change CenteredCappedLaw _ (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hα.cap hg
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
      smul_smul] at h
    exact h
  · exact finite_second_moment_map_positive_smul α hr hα.h₂
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ x : Space, r • x ∂α) = 0
    rw [MeasureTheory.integral_smul, hα.centered, smul_zero]


theorem scaled_ball_four_unique_centered_minimizer {c : ℝ≥0∞} {r : ℝ}
    (hr : 0 < r) (hcap : c = capFour*(ENNReal.ofReal (r^4))⁻¹)
    (μ : Measure Space) (hμ : CenteredCappedLaw c μ) :
    let ν := (c • (volume : Measure Space)).restrict (ball 0 r)
    CenteredCappedLaw c ν ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance ν ↔ μ = ν) := by
  let ν := (c • (volume : Measure Space)).restrict (ball 0 r)
  have hνmap : normalizedBallFour.map (fun x : Space => r • x) = ν := by
    rw [normalized_four_dilate_map hr,Measure.restrict_smul,smul_smul,mul_comm,
      ENNReal.ofReal_inv_of_pos (pow_pos hr _),← hcap,← Measure.restrict_smul]
  have hν : CenteredCappedLaw c ν := by
    rw [hcap,← hνmap]
    exact ballLaw_four_dilate_centeredCap normalizedBallFour_centered_capped hr
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  let g (x : Space) := r • x
  let f (x : Space) := r⁻¹ • x
  have hg : Measurable g := by unfold g; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hfg : f ∘ g = id := by funext x; simp [f,g,smul_smul,inv_mul_cancel₀ hr.ne']
  have hgf : g ∘ f = id := by funext x; simp [f,g,smul_smul,mul_inv_cancel₀ hr.ne']
  have hnormalize : ν.map f = normalizedBallFour := by
    rw [← hνmap,show (fun x : Space => r • x) = g from rfl,Measure.map_map hf hg,
      hfg,Measure.map_id]
  have hc' : c*(ENNReal.ofReal ((r⁻¹)^4))⁻¹ = capFour := by
    rw [hcap,inv_pow,ENNReal.ofReal_inv_of_pos (pow_pos hr _),inv_inv,mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)) ENNReal.ofReal_ne_top,
      mul_one]
  have hμ' : CenteredCappedLaw capFour (μ.map f) := by
    rw [← hc']
    exact ballLaw_four_dilate_centeredCap hμ hr'
  have h := normalized_ball_four_unique_centered_minimizer (μ.map f) hμ'
  rw [← hnormalize] at h
  let _ := hμ.probability
  let _ := hν.probability
  change pairDistanceVariance (ν.map (fun x : Space => r⁻¹ • x)) ≤
    pairDistanceVariance (μ.map (fun x : Space => r⁻¹ • x)) ∧
    (pairDistanceVariance (μ.map (fun x : Space => r⁻¹ • x)) =
      pairDistanceVariance (ν.map (fun x : Space => r⁻¹ • x)) ↔ μ.map f = ν.map f) at h
  rw [pairDistanceVariance_map_positive_smul ν hr',pairDistanceVariance_map_positive_smul μ hr'] at h
  refine ⟨hν, (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr')).mp h.1, ?_⟩
  constructor
  · intro heq
    have he : μ.map f = ν.map f := h.2.mp (congrArg ((r⁻¹)^2 * ·) heq)
    have hh := congrArg (fun a : Measure Space => a.map g) he
    rwa [Measure.map_map hg hf,Measure.map_map hg hf,hgf,Measure.map_id,Measure.map_id] at hh
  · rintro rfl
    rfl

end VarianceDFour
#print axioms VarianceDFour.scaled_ball_four_unique_centered_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
open VarianceCut

noncomputable def volumeRadiusFour (v : ℝ≥0∞) : ℝ :=
  Real.sqrt (Real.sqrt (v.toReal/(Real.pi^2/2)))

theorem volume_radius_four_pos {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    0 < volumeRadiusFour v := by
  unfold volumeRadiusFour
  exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (ENNReal.toReal_pos hv hvt) (by positivity)))

theorem volume_radius_four_pow (v : ℝ≥0∞) :
    (volumeRadiusFour v)^4 = v.toReal/(Real.pi^2/2) := by
  unfold volumeRadiusFour
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

theorem volume_radius_four_vol {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    (volume : Measure Space) (ball 0 (volumeRadiusFour v)) = v := by
  rw [volume_four_ball (volumeRadiusFour v) (by unfold volumeRadiusFour; exact Real.sqrt_nonneg _),
    volume_radius_four_pow,
    mul_div_cancel₀ _ (by positivity : (Real.pi^2/2:ℝ) ≠ 0),ENNReal.ofReal_toReal hvt]

theorem volume_radius_four_cap {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    v⁻¹ = capFour*(ENNReal.ofReal ((volumeRadiusFour v)^4))⁻¹ := by
  have hV0 : ENNReal.ofReal (Real.pi^2/2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  rw [capFour,← ENNReal.mul_inv (Or.inl hV0) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ Real.pi^2/2),
    volume_radius_four_pow,mul_div_cancel₀ _ (by positivity : (Real.pi^2/2:ℝ) ≠ 0),
    ENNReal.ofReal_toReal hvt]

theorem prescribed_volume_ball_four_centered_minimum
    {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (μ : Measure Space) (hμ : CenteredCappedLaw v⁻¹ μ) :
    let ν := (v⁻¹ • (volume : Measure Space)).restrict (ball 0 (volumeRadiusFour v))
    CenteredCappedLaw v⁻¹ ν ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ ∧
      (pairDistanceVariance μ = pairDistanceVariance ν ↔ μ = ν) :=
  scaled_ball_four_unique_centered_minimizer
    (volume_radius_four_pos hv hvt) (volume_radius_four_cap hvt) μ hμ

theorem volume_radius_four_squared (v : ℝ≥0∞) :
    (volumeRadiusFour v)^2 = Real.sqrt (v.toReal/(Real.pi^2/2)) := by
  unfold volumeRadiusFour
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem normalized_four_ball_fixed_volume_variance {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    pairDistanceVariance ((v⁻¹ • (volume : Measure Space)).restrict (ball 0 (volumeRadiusFour v))) =
      (4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)) := by
  let r := volumeRadiusFour v
  have hr := volume_radius_four_pos hv hvt
  have hmap : normalizedBallFour.map (fun z : Space => r • z) =
      (v⁻¹ • (volume : Measure Space)).restrict (ball 0 r) := by
    rw [normalized_four_dilate_map hr,Measure.restrict_smul,smul_smul,mul_comm,
      ENNReal.ofReal_inv_of_pos (pow_pos hr _),← volume_radius_four_cap hvt,← Measure.restrict_smul]
  let _ := normalized_ball_four_probability
  change pairDistanceVariance ((v⁻¹ • (volume : Measure Space)).restrict (ball 0 r)) = _
  rw [← hmap,pairDistanceVariance_map_positive_smul normalizedBallFour hr,
    normalized_ball_four_variance_value,show r^2 = _ from volume_radius_four_squared v]
  ring

end VarianceDFour
#print axioms VarianceDFour.prescribed_volume_ball_four_centered_minimum

open MeasureTheory Set Metric
open scoped ENNReal
namespace DistanceVarianceSet
open VarianceDFour VarianceCut

theorem positive_volume_four_ball_is_competitor {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (z : Space) :
    SetCompetitor v (ball z (volumeRadiusFour v)) := by
  let S := ball z (volumeRadiusFour v)
  let σ := uniformOn v S
  have hVS : (volume : Measure Space) S = v := by
    rw [show S = ball z (volumeRadiusFour v) from rfl, Measure.addHaar_ball_center volume z,
      volume_radius_four_vol hvt]
  let _ := uniformOn_probability v S hv hvt hVS
  have hae : ∀ᵐ x ∂σ, x ∈ S := by
    unfold σ uniformOn
    exact ae_restrict_mem isOpen_ball.measurableSet
  refine ⟨isOpen_ball.measurableSet,hVS,?_⟩
  apply (integrable_const ((2*volumeRadiusFour v)^2 : ℝ)).mono' (by fun_prop)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae,
    measurePreserving_snd.quasiMeasurePreserving.ae hae] with p hp hq
  have hB : ‖p.1-p.2‖ ≤ 2*volumeRadiusFour v := by
    have h := dist_triangle p.1 z p.2
    rw [dist_comm z p.2] at h
    rw [← dist_eq_norm]
    exact h.trans (by linarith [mem_ball.mp hp,mem_ball.mp hq])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

theorem prescribed_volume_four_ball_sharp_shape {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set Space) (hS : MeasurableSet S) (hSV : (volume : Measure Space) S = v) :
    let C := ENNReal.ofReal ((4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)))
    C ≤ pairEvariance (uniformOn v S) ∧
      (pairEvariance (uniformOn v S) = C ↔
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z (volumeRadiusFour v)) := by
  let C := ENNReal.ofReal ((4/3-(16384/(4725*Real.pi))^2)*Real.sqrt (v.toReal/(Real.pi^2/2)))
  let r := volumeRadiusFour v
  let B := ball (0:Space) r
  let ballLaw := uniformOn v B
  let α := uniformOn v S
  have hBC : SetCompetitor v B := positive_volume_four_ball_is_competitor hv hvt 0
  let _ := uniformOn_probability v B hv hvt hBC.2.1
  let _ := uniformOn_probability v S hv hvt hSV
  have hballLaw : pairEvariance ballLaw = C := by
    rw [pairEvariance_eq, if_pos hBC.2.2]
    congr 1
    exact normalized_four_ball_fixed_volume_variance hv hvt
  have hconverse : (∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z r) →
      pairEvariance α = C := by
    rintro ⟨z,hz⟩
    let T := ball z r
    have hTC := positive_volume_four_ball_is_competitor hv hvt z
    let _ := uniformOn_probability v T hv hvt hTC.2.1
    have hα : α = uniformOn v T := by
      unfold α uniformOn
      rw [Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_congr_set hz]
    rw [hα,pairEvariance_eq,if_pos hTC.2.2]
    rw [← hballLaw,pairEvariance_eq,if_pos hBC.2.2]
    have ht : T = (fun x : Space => x-z) ⁻¹' B := by
      ext x
      simp [T,B,mem_ball,dist_eq_norm]
    rw [ht,← uniformOn_translate v B z,variance_map_add]
  by_cases hf : Integrable (fun x : Space × Space => ‖x.1-x.2‖^2) (α.prod α)
  · let z := ∫ x : Space, x ∂α
    let β := α.map (fun x : Space => x + -z)
    have hbC := recenter_cap v⁻¹ α (uniformOn_cap v S) ((second_iff_pair_second α).mpr hf)
    change CappedCentered v⁻¹ β at hbC
    have hbC' : CenteredCappedLaw v⁻¹ β :=
      ⟨hbC.probability,hbC.cap,hbC.second,hbC.centered⟩
    have hvβ : pairVariance β = pairVariance α := variance_map_add α (-z)
    have hmin := prescribed_volume_ball_four_centered_minimum hv hvt β hbC'
    change CenteredCappedLaw v⁻¹ ballLaw ∧ pairVariance ballLaw ≤ pairVariance β ∧
      (pairVariance β = pairVariance ballLaw ↔ β = ballLaw) at hmin
    change C ≤ pairEvariance α ∧ (pairEvariance α = C ↔ _)
    rw [← hballLaw,pairEvariance_eq (μ:=ballLaw),if_pos hBC.2.2,pairEvariance_eq (μ:=α),if_pos hf,← hvβ]
    refine ⟨ENNReal.ofReal_le_ofReal hmin.2.1, ?_⟩
    constructor
    · intro he
      let _ := hbC.probability
      have hbq := ((second_iff_pair_second β).mp hbC.second)
      have he' := (ENNReal.ofReal_eq_ofReal_iff (pairVariance_nonneg β hbq)
        (pairVariance_nonneg ballLaw hBC.2.2)).mp he
      have hBLaw : β = ballLaw := hmin.2.2.mp he'
      have hScenter : ((fun x : Space => x-(-z)) ⁻¹' S) =ᵐ[(volume : Measure Space)] B := by
        apply uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : Space => x-(-z))) hS)
          isOpen_ball.measurableSet
        exact (uniformOn_translate v S (-z)).symm.trans hBLaw
      have hp : MeasurePreserving (fun x : Space => x+(-z)) volume volume :=
        measurePreserving_add_right volume (-z)
      refine ⟨z,?_⟩
      filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually hScenter] with x hx
      change (x+(-z)-(-z) ∈ S) = (x+(-z) ∈ B) at hx
      change (x ∈ S) = (x ∈ ball z r)
      rw [add_sub_cancel_right] at hx
      have hball : (x+(-z) ∈ B) ↔ x ∈ ball z r := by
        simp [B,mem_ball,dist_eq_norm,sub_eq_add_neg]
      rw [hball] at hx
      exact hx
    · intro h
      have hh := hconverse h
      rw [← hballLaw,pairEvariance_eq (μ:=ballLaw),if_pos hBC.2.2,pairEvariance_eq (μ:=α),if_pos hf,← hvβ] at hh
      exact hh
  · have htop : pairEvariance α = ∞ := by rw [pairEvariance_eq,if_neg hf]
    change C ≤ pairEvariance α ∧ (pairEvariance α = C ↔ _)
    refine ⟨(by rw [htop]; exact le_top),⟨fun h => False.elim ?_, hconverse⟩⟩
    rw [htop] at h
    exact ENNReal.ofReal_ne_top h.symm

end DistanceVarianceSet

open MeasureTheory Set Metric
open scoped ENNReal
namespace DistanceVarianceSet
open VarianceDFour

noncomputable def sharpConstantFour : ℝ :=
  (4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi)

theorem explicit_sharp_evariance_four {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set Space) (hS : MeasurableSet S) (hSV : (volume : Measure Space) S = v) :
    let C := ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal)
    C ≤ pairEvariance (uniformOn v S) ∧
      (pairEvariance (uniformOn v S) = C ↔
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z (volumeRadiusFour v)) := by
  have h := prescribed_volume_four_ball_sharp_shape hv hvt S hS hSV
  dsimp only at h ⊢
  have hs : Real.sqrt (v.toReal/(Real.pi^2/2)) =
      (Real.sqrt 2/Real.pi)*Real.sqrt v.toReal := by
    rw [Real.sqrt_div ENNReal.toReal_nonneg,
      Real.sqrt_div (sq_nonneg Real.pi),Real.sqrt_sq Real.pi_pos.le]
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne']
  rw [hs, ← mul_assoc] at h
  exact h

end DistanceVarianceSet
#print axioms DistanceVarianceSet.explicit_sharp_evariance_four

end NativeLow
