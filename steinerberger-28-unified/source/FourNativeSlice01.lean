import PlanarNativeSlice09

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section Dilate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end Dilate

end VarianceCut
#print axioms VarianceCut.pairDistanceVariance_map_positive_smul
#print axioms VarianceCut.planar_map_radius_to_unit_disk

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive

abbrev Transverse := WithLp 2 (ℂ × ℂ)
abbrev Space := WithLp 2 (Transverse × ℝ)
abbrev toSpace := @WithLp.toLp 2 (Transverse × ℝ)

theorem slice_mem_unit_ball (z : Transverse) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) := by
  have hn : ‖toSpace (z,t)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = ‖z‖^2 + t^2
    rw [Real.norm_eq_abs, sq_abs]
  simp only [mem_ball, dist_zero_right, mem_Ioo, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hs : ‖toSpace (z,t)‖^2 < 1 := by nlinarith [norm_nonneg (toSpace (z,t))]
    rw [hn] at hs
    have ht : t^2 < 1 := by nlinarith [sq_nonneg ‖z‖]
    have ht' : |t| < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    exact ⟨abs_lt.mp ht', by linarith⟩
  · rintro ⟨_,hz⟩
    have hs : ‖toSpace (z,t)‖^2 < 1 := by rw [hn]; linarith
    nlinarith [norm_nonneg (toSpace (z,t))]

/-- Slicing the open Euclidean five-ball at real height t produces the open
four-ball of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:Transverse) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (Transverse×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp Transverse ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : Transverse×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 Transverse ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (Transverse×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure Transverse).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : Transverse×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : Transverse×ℝ, B.indicator (fun p => f (g p)) p := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    change (ball (0:Space) 1).indicator f (g p) = B.indicator (fun p => f (g p)) p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show g p ∈ ball (0:Space) 1 from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show g p ∉ ball (0:Space) 1 from hp)]
  rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIP,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:Transverse) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:Transverse) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:Transverse) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : Transverse) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDFive
#print axioms VarianceDFive.volume_integral_unit_ball_slices

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive

theorem finrank_transverse : Module.finrank ℝ Transverse = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]

theorem finrank_space : Module.finrank ℝ Space = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

theorem volume_ball_four (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Transverse) (ball 0 r) = ENNReal.ofReal (Real.pi^2/2*r^4) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) finrank_transverse,
    finrank_transverse, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num
  ring

theorem volume_ball_five_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (8*Real.pi^2/15) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) finrank_space]
  norm_num [finrank_space, Nat.doubleFactorial]
  congr 1
  ring

noncomputable def normalizedBallFive : Measure Space :=
  (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ • volume.restrict (ball (0:Space) 1)
theorem vertical_integral_normalized_ball_five (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallFive) =
      (15/16:ℝ) * (∫ t in (-1:ℝ)..1, (1-t^2)^2*f t) := by
  rw [normalizedBallFive, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 Transverse ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (Real.pi^2/2)*((1-t^2)^2*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_four _ (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi^2/2*(Real.sqrt (1-t^2))^4),
      show (Real.sqrt (1-t^2))^4 = (1-t^2)^2 by rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt hb]]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 8*Real.pi^2/15 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_five_probability : IsProbabilityMeasure normalizedBallFive := by
  constructor
  rw [normalizedBallFive, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_ball_five_unit]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_ball_five_ae_unit :
    ∀ᵐ p ∂normalizedBallFive, p ∈ ball (0:Space) 1 := by
  rw [normalizedBallFive, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

theorem normalized_ball_five_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedBallFive.map L = normalizedBallFive := by
  let B : Set Space := ball 0 1
  let ω := (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : normalizedBallFive = ω.restrict B := by
    simp [normalizedBallFive, ω, B]
  rw [hν]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]


end VarianceDFive
#print axioms VarianceDFive.vertical_integral_normalized_ball_five

namespace VarianceDFive
theorem weighted_radial_five_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      (8*Real.pi^2/3) * ∫ u : ℝ in (0:ℝ)..R, u^4*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = 8*Real.pi^2/15 := by
    rw [measureReal_def, volume_ball_five_unit, ENNReal.toReal_ofReal (by positivity)]
  let F := (Iio R).indicator f
  have hEq : (∫ z : Space in ball 0 R, f ‖z‖) = ∫ z : Space, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Space => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Space) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Space) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, finrank_space, hv]
  norm_num only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u^4 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^4*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^4*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^4*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^4*F u = (Iio R).indicator (fun u => u^4*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


theorem radial_integral_normalized_ball_five (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallFive) = 5 * (∫ u in (0:ℝ)..1, u^4*f u) := by
  rw [normalizedBallFive, MeasureTheory.integral_smul_measure, weighted_radial_five_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 8*Real.pi^2/15 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem radial_moment_normalized_ball_five (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallFive) = 5 / ((n:ℝ)+5) := by
  rw [radial_integral_normalized_ball_five (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring


end VarianceDFive

open MeasureTheory Set intervalIntegral Metric
open scoped ENNReal
namespace VarianceDFive

noncomputable def tweight (u : ℝ) : ℝ := (1-u^2)^2

noncomputable def vertexAbs (t : ℝ) : ℝ := (5+15*t^2-5*t^4+t^6)/16

noncomputable def signedPrimitive (t u : ℝ) : ℝ :=
  t*u - 2*t*u^3/3 + t*u^5/5 - u^2/2 + u^4/2 - u^6/6

theorem signedPrimitive_deriv (t u : ℝ) :
    HasDerivAt (signedPrimitive t) (tweight u * (t-u)) u := by
  have h₁ := (hasDerivAt_id u).const_mul t
  have h₂ := (((hasDerivAt_id u).pow 3).const_mul (2*t)).div_const 3
  have h₃ := (((hasDerivAt_id u).pow 5).const_mul t).div_const 5
  have h₄ := ((hasDerivAt_id u).pow 2).div_const 2
  have h₅ := ((hasDerivAt_id u).pow 4).div_const 2
  have h₆ := ((hasDerivAt_id u).pow 6).div_const 6
  convert (((((h₁.sub h₂).add h₃).sub h₄).add h₅).sub h₆) using 1 <;> try rfl
  norm_num [tweight]
  ring

theorem one_coordinate_abs_profile {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    (15/16:ℝ) * (∫ u in (-1:ℝ)..1, tweight u * |t-u|) = vertexAbs t := by
  have hf : Continuous (fun u : ℝ => tweight u * |t-u|) := by unfold tweight; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) t)
    (hf.intervalIntegrable t 1)]
  have h₁ : (∫ u in (-1:ℝ)..t, tweight u*|t-u|) = ∫ u in (-1:ℝ)..t, tweight u*(t-u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have h₂ : (∫ u in t..(1:ℝ), tweight u*|t-u|) = -(∫ u in t..(1:ℝ), tweight u*(t-u)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.2] at hu
    simp [abs_of_nonpos (sub_nonpos.mpr hu.1)]
    ring
  have hc : Continuous (fun u : ℝ => tweight u * (t-u)) := by unfold tweight; fun_prop
  rw [h₁, h₂, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => signedPrimitive_deriv t u)
    (hc.intervalIntegrable (-1) t), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => signedPrimitive_deriv t u) (hc.intervalIntegrable t 1)]
  unfold vertexAbs signedPrimitive
  ring

theorem mean_abs_coordinate_five :
    (∫ x : Space, |x.snd| ∂normalizedBallFive) = 5/16 := by
  rw [vertical_integral_normalized_ball_five (fun t : ℝ => |t|) (by fun_prop)]
  have h := one_coordinate_abs_profile (t := 0) (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  simpa [tweight, vertexAbs] using h

noncomputable def pairPrimitive (t : ℝ) : ℝ :=
  t^11/176 - 7*t^9/144 + 13*t^7/56 - 3*t^5/8 + 5*t^3/48 + 5*t/16

theorem pairPrimitive_deriv (u : ℝ) : HasDerivAt pairPrimitive (tweight u * vertexAbs u) u := by
  have h₁ := ((hasDerivAt_id u).pow 11).div_const 176
  have h₂ := (((hasDerivAt_id u).pow 9).const_mul 7).div_const 144
  have h₃ := (((hasDerivAt_id u).pow 7).const_mul 13).div_const 56
  have h₄ := (((hasDerivAt_id u).pow 5).const_mul 3).div_const 8
  have h₅ := (((hasDerivAt_id u).pow 3).const_mul 5).div_const 48
  have h₆ := ((hasDerivAt_id u).const_mul 5).div_const 16
  convert (((((h₁.sub h₂).add h₃).sub h₄).add h₅).add h₆) using 1 <;> try rfl
  norm_num [tweight, vertexAbs]
  ring

theorem mean_abs_coordinate_diff_five :
    (∫ p : Space × Space, |p.1.snd-p.2.snd| ∂normalizedBallFive.prod normalizedBallFive) = 100/231 := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  have hI : Integrable (fun p : Space × Space => |p.1.snd-p.2.snd|) (ν.prod ν) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    have hμ : ∀ᵐ z ∂ν, z.snd ∈ Ioo (-1:ℝ) 1 := by
      filter_upwards [normalized_ball_five_ae_unit] with z hz
      exact ((slice_mem_unit_ball z.fst z.snd).mp hz).1
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ, measurePreserving_snd.quasiMeasurePreserving.ae hμ] with p h₁ h₂
    change ‖|p.1.snd-p.2.snd|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  rw [integral_prod _ hI]
  have hEq :
      (∫ x : Space, ∫ y : Space, |x.snd-y.snd| ∂ν ∂ν) = ∫ x : Space, vertexAbs x.snd ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [normalized_ball_five_ae_unit] with x hx
    have hx' : x.snd ∈ Icc (-1:ℝ) 1 := by
      have h := ((slice_mem_unit_ball x.fst x.snd).mp hx).1
      exact ⟨h.1.le,h.2.le⟩
    change (∫ y : Space, |x.snd-y.snd| ∂normalizedBallFive) = vertexAbs x.snd
    rw [vertical_integral_normalized_ball_five (fun u : ℝ => |x.snd-u|) (by fun_prop)]
    exact one_coordinate_abs_profile hx'
  rw [hEq]
  change (∫ x : Space, vertexAbs x.snd ∂normalizedBallFive) = _
  have hC : Continuous vertexAbs := by unfold vertexAbs; fun_prop
  rw [vertical_integral_normalized_ball_five vertexAbs hC]
  change (15/16:ℝ) * (∫ t in (-1:ℝ)..1, tweight t * vertexAbs t) = _
  have hc : Continuous (fun t : ℝ => tweight t * vertexAbs t) := by unfold tweight vertexAbs; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => pairPrimitive_deriv z)
    (hc.intervalIntegrable _ _)]
  norm_num [pairPrimitive]

end VarianceDFive
#print axioms VarianceDFive.mean_abs_coordinate_five
#print axioms VarianceDFive.mean_abs_coordinate_diff_five

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive

noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis (r : ℝ) : ‖axis r‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Transverse)‖^2 + ‖r‖^2 = |r|^2
  simp [Real.norm_eq_abs]

theorem axis_inner (r : ℝ) (x : Space) : ⟪axis r,x⟫ = r*x.snd := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Transverse), x.fst⟫ + ⟪r,x.snd⟫ = _
  simp [mul_comm]

theorem mean_abs_projection_five (w : Space) :
    (∫ x : Space, |⟪w,x⟫| ∂normalizedBallFive) = (5/16:ℝ)*‖w‖ := by
  let ν := normalizedBallFive
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl : ∀ z : Space, |⟪w,z⟫| = ‖w‖*|(L z).snd| := by
    intro z
    rw [← L.inner_map_map, hL, axis_inner, abs_mul, abs_of_nonneg (norm_nonneg _)]
  change (∫ x : Space, |⟪w,x⟫| ∂ν) = _
  calc
    _ = ‖w‖ * (∫ z, |(L z).snd| ∂ν) := by simp_rw [hl, MeasureTheory.integral_const_mul]
    _ = ‖w‖ * (∫ z : Space, |z.snd| ∂ν.map L) := by
      have hc : Continuous (fun z : Space => |z.snd|) := by fun_prop
      rw [integral_map L.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
    _ = _ := by
      rw [show ν.map L = normalizedBallFive from normalized_ball_five_invariant L,
        mean_abs_coordinate_five, mul_comm]

theorem mean_abs_projection_diff_five (w : Space) :
    (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂normalizedBallFive.prod normalizedBallFive) =
        (100/231:ℝ)*‖w‖ := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  have he : ‖w‖ = ‖axis ‖w‖‖ := by rw [norm_axis, abs_of_nonneg (norm_nonneg _)]
  let L : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ ({w-axis ‖w‖} : Set Space)).orthogonal.reflection
  have hL : L w = axis ‖w‖ := Submodule.reflection_sub he
  have hl (p : Space × Space) : |⟪w,p.1-p.2⟫| = ‖w‖*|(L p.1).snd-(L p.2).snd| := by
    rw [← L.inner_map_map, hL, axis_inner, L.map_sub]
    change |‖w‖*((L p.1).snd-(L p.2).snd)| = _
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  let g : Space × Space → Space × Space := Prod.map L L
  have hg : Measurable g := L.continuous.measurable.prodMap L.continuous.measurable
  have hgν : (ν.prod ν).map g = ν.prod ν := by
    unfold g
    rw [← Measure.map_prod_map ν ν L.continuous.measurable L.continuous.measurable]
    rw [show ν.map L = ν from normalized_ball_five_invariant L]
  change (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂ν.prod ν) = _
  simp_rw [hl, MeasureTheory.integral_const_mul]
  have hEq : (∫ p : Space × Space, |(L p.1).snd-(L p.2).snd| ∂ν.prod ν) =
      ∫ p : Space × Space, |p.1.snd-p.2.snd| ∂(ν.prod ν).map g := by
    have hc : Continuous (fun p : Space × Space => |p.1.snd-p.2.snd|) := by fun_prop
    rw [integral_map hg.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [hEq, hgν, show ν = normalizedBallFive from rfl, mean_abs_coordinate_diff_five, mul_comm]

theorem normalized_ball_five_pair_mean :
    (∫ p : Space × Space, ‖p.1-p.2‖ ∂normalizedBallFive.prod normalizedBallFive) = 800/693 := by
  let ν := normalizedBallFive
  let _ : IsProbabilityMeasure ν := normalized_ball_five_probability
  let f (p : Space × (Space × Space)) := |⟪p.1, p.2.1-p.2.2⟫|
  have hf : Integrable f (ν.prod (ν.prod ν)) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold f; fun_prop)
    have hμ : ∀ᵐ z ∂ν, ‖z‖ < 1 := by
      filter_upwards [normalized_ball_five_ae_unit] with z hz
      simpa only [mem_ball,dist_zero_right] using hz
    have hνν : ∀ᵐ p ∂ν.prod ν, ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 :=
      (measurePreserving_fst.quasiMeasurePreserving.ae hμ).and
        (measurePreserving_snd.quasiMeasurePreserving.ae hμ)
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ,
      measurePreserving_snd.quasiMeasurePreserving.ae hνν] with p hp hq
    change ‖|⟪p.1,p.2.1-p.2.2⟫|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    apply (abs_real_inner_le_norm _ _).trans
    have hh := norm_sub_le p.2.1 p.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (norm_nonneg (p.2.1-p.2.2))]
  have hg₁ := integral_prod f hf
  have hg₂ := integral_prod_symm f hf
  have hA : (∫ p, f p ∂ν.prod (ν.prod ν)) = (100/231:ℝ)*(5/6) := by
    rw [hg₁]
    change (∫ x : Space, (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) ∂ν) = _
    have hh (x : Space) : (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) =
        (100/231:ℝ)*‖x‖ := mean_abs_projection_diff_five x
    simp_rw [hh, MeasureTheory.integral_const_mul]
    have h := radial_moment_normalized_ball_five 1
    norm_num at h
    exact congrArg ((100/231:ℝ)*·) h
  have hB : (∫ p, f p ∂ν.prod (ν.prod ν)) =
      (5/16:ℝ)*(∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) := by
    rw [hg₂]
    change (∫ p : Space × Space, (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) ∂ν.prod ν) = _
    have hh (p : Space × Space) : (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) =
        (5/16:ℝ)*‖p.1-p.2‖ := by
      simp_rw [real_inner_comm (p.1-p.2)]
      exact mean_abs_projection_five (p.1-p.2)
    simp_rw [hh, MeasureTheory.integral_const_mul]
  change (∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) = _
  linarith [hB.symm.trans hA]

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_pair_mean

open MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace VarianceDFive
open VarianceCut

noncomputable def capFive : ℝ≥0∞ := (ENNReal.ofReal (8*Real.pi^2/15))⁻¹

theorem normalized_ball_five_as_restrict :
    normalizedBallFive = (capFive • (volume : Measure Space)).restrict (ball 0 1) := by
  rw [normalizedBallFive, capFive, Measure.restrict_smul]

theorem volume_five_ball_pos {r : ℝ} (hr : 0 < r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15) := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_space, volume_ball_five_unit]

theorem normalized_five_dilate_map {r : ℝ} (hr : 0 < r) :
    normalizedBallFive.map (fun x : Space => r • x) =
      (ENNReal.ofReal (r^5)⁻¹) • ((capFive • (volume : Measure Space)).restrict (ball 0 r)) := by
  let g (x : Space) := r • x
  let ω := capFive • (volume : Measure Space)
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : g ⁻¹' ball (0:Space) r = ball 0 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, g, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h
      exact (mul_lt_mul_iff_of_pos_left hr).mp (by simpa only [mul_one] using h)
    · intro h
      simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hr).mpr h
  have hscale : ω.map g = (ENNReal.ofReal (r^5)⁻¹) • ω := by
    unfold ω g
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), smul_comm]
  rw [normalized_ball_five_as_restrict]
  change (ω.restrict (ball 0 1)).map g = _
  rw [← Measure.restrict_smul, ← hscale]
  ext U hU
  rw [Measure.map_apply hg hU, Measure.restrict_apply (hg hU), Measure.restrict_apply hU, ← hpre,
    ← Set.preimage_inter, ← Measure.map_apply hg (hU.inter isOpen_ball.measurableSet)]

theorem innerSpaceMean_five_dilation (α : Measure Space) [IsProbabilityMeasure α]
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

theorem normalized_ball_five_first_moment :
    Integrable (fun x : Space => ‖x‖) normalizedBallFive := by
  let _ := normalized_ball_five_probability
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  filter_upwards [normalized_ball_five_ae_unit] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le

theorem normalized_ball_five_endpoint_gap {r : ℝ} (hr : 1 < r) (e : Space) (he : ‖e‖ = 1) :
    (r-1)*(800/693:ℝ) ≤
      2*(1-(r^5)⁻¹)*(distancePotential normalizedBallFive e - 800/693 + r-1) := by
  let μ := normalizedBallFive
  let g (x : Space) := r • x
  let ν := μ.map g
  let ω := capFive • (volume : Measure Space)
  let P := distancePotential μ
  let A := ball (0:Space) r \ ball 0 1
  let m : ℝ := 800/693
  let r5 := r^5
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr5 : 0 < r5 := pow_pos hr0 _
  let _ : IsProbabilityMeasure μ := normalized_ball_five_probability
  have hg : Measurable g := by unfold g; fun_prop
  let _ : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map hg.aemeasurable
  have hμ : Integrable (fun x : Space => ‖x‖) μ := normalized_ball_five_first_moment
  have hν : Integrable (fun x : Space => ‖x‖) ν := by
    change Integrable (fun x : Space => ‖x‖) (μ.map g)
    apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun x : Space => ‖r • x‖) μ
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] using hμ.const_mul r
  have hm : innerSpaceMean μ μ = m := normalized_ball_five_pair_mean
  have hνm : innerSpaceMean ν ν = r*m := by
    rw [show ν = μ.map (fun x : Space => r • x) from rfl, innerSpaceMean_five_dilation μ hr0, hm]
  have hdef := distance_mean_deficit ν μ hν hμ
  rw [hνm, hm, potential_integral μ μ hμ hμ, hm] at hdef
  change r*m-m ≤ 2*((∫ x : Space, P x ∂ν)-m) at hdef
  have hvol (t : ℝ) (ht : 0 < t) : ω (ball (0:Space) t) = ENNReal.ofReal (t^5) := by
    unfold ω
    rw [Measure.smul_apply, smul_eq_mul, volume_five_ball_pos ht, capFive]
    rw [mul_left_comm, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top, mul_one]
  have hsub : ball (0:Space) 1 ⊆ ball 0 r := ball_subset_ball hr.le
  have hAvol : ω.real A = r5-1 := by
    unfold A
    rw [measureReal_sdiff hsub isOpen_ball.measurableSet (by rw [hvol r hr0]; exact ENNReal.ofReal_ne_top),
      measureReal_def, measureReal_def, hvol r hr0, hvol 1 one_pos]
    simp [ENNReal.toReal_ofReal, hr5.le, r5]
  have hBound (x : Space) (hx : x ∈ A) : P x ≤ P e + r-1 := by
    have hxR : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx.1
    have hx1 : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball,dist_zero_right] using h))
    have hEq : P x = P (‖x‖ • e) := by
      apply potential_eq_of_norm_eq μ normalized_ball_five_invariant
      rw [norm_smul, he, Real.norm_of_nonneg (norm_nonneg _), mul_one]
    have hd : dist (‖x‖ • e) e = ‖x‖-1 := by
      rw [dist_eq_norm, show ‖x‖ • e - e = (‖x‖-1) • e by rw [sub_smul,one_smul],
        norm_smul, he,
        Real.norm_of_nonneg (sub_nonneg.mpr hx1), mul_one]
    have hh := (potential_lipschitz μ hμ).dist_le_mul (‖x‖ • e) e
    rw [NNReal.coe_one, one_mul, hd, Real.dist_eq] at hh
    change |P (‖x‖ • e)-P e| ≤ _ at hh
    rw [← hEq] at hh
    linarith [le_abs_self (P x-P e)]
  have hI : IntegrableOn P (ball 0 r) ω := by
    have hc : Continuous P := (potential_lipschitz μ hμ).continuous
    have hi : IntegrableOn P (ball 0 r) (volume : Measure Space) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    change Integrable P ((capFive • (volume : Measure Space)).restrict (ball 0 r))
    rw [Measure.restrict_smul]
    exact hi.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hIA : IntegrableOn P A ω := hI.mono_set sdiff_subset
  have hC : Integrable (fun _ : Space => P e+r-1) (ω.restrict A) := by
    let _ : IsFiniteMeasure (ω.restrict (ball 0 r)) := ⟨by
      rw [Measure.restrict_apply_univ,hvol r hr0]; exact ENNReal.ofReal_lt_top⟩
    let _ : IsFiniteMeasure (ω.restrict A) := isFiniteMeasure_of_le _
      (Measure.restrict_mono sdiff_subset le_rfl)
    exact integrable_const _
  have hU : (∫ x in A, P x ∂ω) ≤ (r5-1)*(P e+r-1) := by
    have hh := integral_mono_ae hIA hC
      ((ae_restrict_mem (MeasurableSet.diff isOpen_ball.measurableSet isOpen_ball.measurableSet)).mono
        hBound)
    rw [MeasureTheory.integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def, hAvol, smul_eq_mul] at hh
    exact hh
  have hsplit : (∫ x in ball 0 r, P x ∂ω) = (∫ x in A, P x ∂ω) + m := by
    have h := setIntegral_sdiff isOpen_ball.measurableSet hI hsub
    have h1 : (∫ x in ball 0 1, P x ∂ω) = m := by
      rw [← normalized_ball_five_as_restrict]
      exact (potential_integral μ μ hμ hμ).trans hm
    rw [h1] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hνcap : ν = ENNReal.ofReal (r5⁻¹) • ω.restrict (ball 0 r) := normalized_five_dilate_map hr0
  have hνP : (∫ x : Space, P x ∂ν) ≤ (r5⁻¹)*((r5-1)*(P e+r-1)+m) := by
    rw [hνcap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr5.le),
      smul_eq_mul, hsplit]
    exact mul_le_mul_of_nonneg_left (add_le_add hU le_rfl) (inv_nonneg.mpr hr5.le)
  have htmp : r5⁻¹*((r5-1)*(P e+r-1)+m)-m =
      (1-r5⁻¹)*(P e-m+r-1) := by field_simp [hr5.ne']; ring
  change (r-1)*m ≤ 2*(1-r5⁻¹)*(P e-m+r-1)
  calc
    (r-1)*m = r*m-m := by ring
    _ ≤ 2*((∫ x : Space, P x ∂ν)-m) := hdef
    _ ≤ 2*(r5⁻¹*((r5-1)*(P e+r-1)+m)-m) := by gcongr
    _ = 2*(1-r5⁻¹)*(P e-m+r-1) := by rw [htmp, mul_assoc]

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_endpoint_gap

end NativeLow
