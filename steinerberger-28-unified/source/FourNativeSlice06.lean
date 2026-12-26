import FourNativeSlice05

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
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

abbrev Transverse := WithLp 2 (ℂ × ℝ)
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

/-- Slicing the open Euclidean four-ball at real height t produces the open
three-ball of radius sqrt(1-t²). The formula includes the exact volume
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

end VarianceDFour
#print axioms VarianceDFour.volume_integral_unit_ball_slices

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour

theorem finrank_transverse : Module.finrank ℝ Transverse = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]

theorem finrank_space : Module.finrank ℝ Space = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Transverse×ℝ)).finrank_eq, Module.finrank_prod,
    finrank_transverse, Module.finrank_self]

theorem volume_transverse_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Transverse) (ball 0 r) = ENNReal.ofReal (4*Real.pi/3*r^3) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) finrank_transverse,
    finrank_transverse, ← ENNReal.ofReal_pow hr]
  norm_num [Nat.doubleFactorial]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  ring

theorem volume_four_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Space) (ball 0 r) = ENNReal.ofReal (Real.pi^2/2*r^4) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) finrank_space,
    finrank_space, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _)]
  congr 1
  norm_num
  ring

noncomputable def normalizedBallFour : Measure Space :=
  (ENNReal.ofReal (Real.pi^2/2))⁻¹ • volume.restrict (ball (0:Space) 1)

theorem volume_four_ball_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (Real.pi^2/2) := by
  simpa using volume_four_ball 1 zero_le_one
theorem vertical_integral_normalized_ball_four (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p : Space, f p.snd ∂normalizedBallFour) =
      (8/(3*Real.pi):ℝ) * (∫ t in (-1:ℝ)..1, (1-t^2)^(3/2:ℝ)*f t) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices (fun p : Space => f p.snd) (hf.comp (WithLp.continuous_snd 2 Transverse ℝ))]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f (toSpace (z,t)).snd) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (4*Real.pi/3)*((1-t^2)^(3/2:ℝ)*f t) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hb : 0 ≤ 1-t^2 := by
      have ht' : |t| < 1 := abs_lt.mpr ht
      nlinarith [abs_nonneg t, sq_abs t]
    change (∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)), f t) = _
    rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_transverse_ball _ (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi/3*(Real.sqrt (1-t^2))^3),
      show (Real.sqrt (1-t^2))^3 = (1-t^2)^(3/2:ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]
        norm_num]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_four_probability : IsProbabilityMeasure normalizedBallFour := by
  constructor
  rw [normalizedBallFour, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_four_ball_unit]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_ball_four_ae_unit :
    ∀ᵐ p ∂normalizedBallFour, p ∈ ball (0:Space) 1 := by
  rw [normalizedBallFour, ← Measure.restrict_smul]
  exact ae_restrict_mem isOpen_ball.measurableSet

theorem normalized_ball_four_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedBallFour.map L = normalizedBallFour := by
  let B : Set Space := ball 0 1
  let ω := (ENNReal.ofReal (Real.pi^2/2))⁻¹ • (volume : Measure Space)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hν : normalizedBallFour = ω.restrict B := by
    simp [normalizedBallFour, ω, B]
  rw [hν]
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isOpen_ball.measurableSet)]
  congr 1
  ext z
  simp [B, mem_ball, dist_zero_right]


end VarianceDFour
#print axioms VarianceDFour.vertical_integral_normalized_ball_four

namespace VarianceDFour
theorem weighted_radial_four_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      (2*Real.pi^2) * ∫ u : ℝ in (0:ℝ)..R, u^3*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = Real.pi^2/2 := by
    rw [measureReal_def, volume_four_ball_unit, ENNReal.toReal_ofReal (by positivity)]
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
  have hI : (∫ u : ℝ in Ioi 0, u^3 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^3*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^3*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^3*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^3*F u = (Iio R).indicator (fun u => u^3*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


theorem radial_integral_normalized_ball_four (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallFour) = 4 * (∫ u in (0:ℝ)..1, u^3*f u) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure, weighted_radial_four_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem radial_moment_normalized_ball_four (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallFour) = 4 / ((n:ℝ)+4) := by
  rw [radial_integral_normalized_ball_four (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring


end VarianceDFour


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem integral_polar_volume (f : E → ℝ) :
    (∫ x, f x ∂(volume : Measure E)) =
      ∫ q : sphere (0:E) 1 × Ioi (0:ℝ), f (q.2.1 • q.1.1)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun q => f (q.2.1 • q.1.1)
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), f x.1 ∂((volume : Measure E).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
      have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) F
      have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
        unfold F
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
      simpa only [he] using h

theorem integral_ball_homogeneous_eq_polar_product (f : E → ℝ) (k : ℕ)
    (hf : ∀ (r : ℝ), 0 ≤ r → ∀ x : E, f (r • x) = r^k * f x) :
    (∫ x : E in ball 0 1, f x) =
      (∫ θ : sphere (0:E) 1, f θ.1 ∂(volume : Measure E).toSphere) *
      ∫ r : Ioi (0:ℝ), (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) r
        ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, integral_polar_volume]
  rw [← MeasureTheory.integral_prod_mul]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hr : 0 < q.2.1 := q.2.2
  have hm : q.2.1 • q.1.1 ∈ ball (0:E) 1 ↔ q.2 ∈ Iio ⟨1,mem_Ioi.mpr one_pos⟩ := by
    change q.2.1 • q.1.1 ∈ ball (0:E) 1 ↔ q.2.1 < 1
    simp [mem_ball, dist_zero_right, norm_smul, abs_of_pos hr, hθ]
  change (ball (0:E) 1).indicator f (q.2.1 • q.1.1) =
    f q.1.1 * (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) q.2
  by_cases h : q.2 ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
  · rw [indicator_of_mem h, indicator_of_mem (hm.mpr h), hf _ hr.le, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mp h), mul_zero]

end VarianceDFour
#print axioms VarianceDFour.integral_ball_homogeneous_eq_polar_product

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem lintegral_polar_volume (f : E → ℝ≥0∞) :
    (∫⁻ x, f x ∂(volume : Measure E)) =
      ∫⁻ q : sphere (0:E) 1 × Ioi (0:ℝ), f (q.2.1 • q.1.1)
        ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ≥0∞ := fun q => f (q.2.1 • q.1.1)
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), f x.1 ∂((volume : Measure E).comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
      have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) F
      have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
        unfold F
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
      simpa only [he] using h

end VarianceDFour

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDFour

theorem radial_polar_four_integral (k : ℕ) :
    (∫ r : Ioi (0:ℝ), (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator (fun r : Ioi (0:ℝ) => r.1^k) r
        ∂Measure.volumeIoiPow 3) = 1 / ((k:ℝ)+4) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · have he (r : Ioi (0:ℝ)) :
        Real.toNNReal (r.1^3) • (Iio ⟨1,mem_Ioi.mpr one_pos⟩).indicator
          (fun u : Ioi (0:ℝ) => u.1^k) r =
          (Iio (1:ℝ)).indicator (fun u => u^(3+k)) r.1 := by
      have hr : 0 ≤ r.1 := r.2.out.le
      have hi : r ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ)) ↔ r.1 ∈ Iio (1:ℝ) := Iff.rfl
      by_cases h : r ∈ Iio (⟨1,mem_Ioi.mpr one_pos⟩ : Ioi (0:ℝ))
      · rw [indicator_of_mem h, indicator_of_mem (hi.mp h), NNReal.smul_def,
          Real.coe_toNNReal _ (pow_nonneg hr _), smul_eq_mul, pow_add]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hi.mpr h), smul_zero]
    simp_rw [he]
    rw [integral_subtype_comap measurableSet_Ioi,
      MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi,
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [integral_pow]
    norm_num [add_comm k 3]
    ring
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end VarianceDFour

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

theorem scalar_sphere_mean_integral :
    (∫ t in (-1:ℝ)..1, Real.sqrt (2-2*t) * Real.sqrt (1-t^2)) = 32/15 := by
  let f (u : ℝ) := Real.sqrt 2 * (2*u^(1/2:ℝ)-u^(3/2:ℝ))
  have hc : (∫ t in (-1:ℝ)..1, Real.sqrt (2-2*t) * Real.sqrt (1-t^2)) =
      ∫ t in (-1:ℝ)..1, f (t+1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have h₀ : 0 ≤ 1-t := by linarith [ht.2]
    have h₁ : 0 ≤ t+1 := by linarith [ht.1]
    have hsq : 1-t^2 = (1-t)*(t+1) := by ring
    change Real.sqrt (2-2*t) * Real.sqrt (1-t^2) = f (t+1)
    rw [show 2-2*t = 2*(1-t) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      hsq, Real.sqrt_mul h₀]
    unfold f
    rw [show (t+1)^(3/2:ℝ) = (t+1) * (t+1)^(1/2:ℝ) by
      rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add' h₁ (by norm_num), Real.rpow_one],
      ← Real.sqrt_eq_rpow]
    calc
      _ = Real.sqrt 2 * (Real.sqrt (1-t))^2 * Real.sqrt (t+1) := by ring
      _ = _ := by rw [Real.sq_sqrt h₀]; ring
  rw [hc, intervalIntegral.integral_comp_add_right]
  norm_num only [neg_add_cancel, show (1:ℝ)+1=2 by norm_num]
  unfold f
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2)).intervalIntegrable 0 2 |>.const_mul 2)
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).intervalIntegrable 0 2),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 3/2))]
  rw [show (1/2:ℝ)+1 = 1+1/2 by ring, show (3/2:ℝ)+1 = 2+1/2 by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_one, Real.rpow_two, ← Real.sqrt_eq_rpow]
  norm_num [Real.zero_rpow (by norm_num : (1:ℝ)+1/2 ≠ 0),
    Real.zero_rpow (by norm_num : (2:ℝ)+1/2 ≠ 0)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end VarianceDFour
#print axioms VarianceDFour.scalar_sphere_mean_integral

end NativeLow
