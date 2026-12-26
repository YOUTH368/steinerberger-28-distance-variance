import PlanarNativeSlice06

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set
open Filter ProbabilityTheory
open scoped Topology
open MeasureTheory Set Metric
open scoped ENNReal
open scoped Laplacian Topology ENNReal
open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
namespace VarianceCut

/-- A uniformly capped unit disk, when normalized, is centered and has a finite second moment. -/
theorem planar_disk_centered_capped_of_probability {c : ℝ≥0∞}
    [IsProbabilityMeasure ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))] :
    CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  let ν := ω.restrict B
  refine ⟨inferInstance, Measure.restrict_le_self, ?_, ?_⟩
  · apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := ω) (show MeasurableSet B from isClosed_closedBall.measurableSet)] with z hz
    have hz' : ‖z‖ ≤ 1 := by simpa [B, mem_closedBall, dist_zero_right] using hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  · let L : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
    have hEq : ν.map L = ν := planar_disk_cap_invariant c L
    have hMap := integral_map (μ := ν) (f := (fun z : ℂ => z)) L.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [hEq] at hMap
    change (∫ z : ℂ, z ∂ν) = (∫ z : ℂ, -z ∂ν) at hMap
    rw [integral_neg] at hMap
    exact eq_of_sub_eq_zero (by
      calc
        (∫ z : ℂ, z ∂ν) - 0 = (1/2:ℂ) * ((∫ z : ℂ, z ∂ν) + (∫ z : ℂ, z ∂ν)) := by ring
        _ = 0 := by nth_rw 2 [hMap]; simp)
end VarianceCut
#print axioms VarianceCut.planar_disk_centered_capped_of_probability

namespace VarianceCut

theorem planar_closed_unit_disk_volume :
    (volume : Measure ℂ) (closedBall 0 1) = ENNReal.ofReal Real.pi := by
  have hVolOpen : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    have hh := disk_radial_weighted_integral (fun _ => 1)
    simp only [mul_one] at hh
    rw [show (∫ r : ℝ in (0:ℝ)..1, r) = 1/2 by
      simpa only [pow_one] using (show (∫ r : ℝ in (0:ℝ)..1, r^1) = 1/2 by rw [integral_pow]; norm_num)] at hh
    simp only [integral_const, smul_eq_mul, mul_one] at hh
    rw [measureReal_def, Measure.restrict_apply_univ] at hh
    rw [measureReal_def]
    linarith
  have hOpenEq : (volume : Measure ℂ) (closedBall 0 1) = volume (ball (0:ℂ) 1) := by
    have hh := congrArg (fun μ : Measure ℂ => μ univ) closedDisk_restrict_eq_open
    simpa only [Measure.restrict_apply_univ] using hh
  rw [hOpenEq, ← hVolOpen]
  exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm

theorem planar_normalized_disk_probability :
    IsProbabilityMeasure (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  constructor
  rw [Measure.restrict_smul, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    planar_closed_unit_disk_volume]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos) ENNReal.ofReal_ne_top

theorem planar_normalized_disk_centered_capped :
    CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)) := by
  let _ := planar_normalized_disk_probability
  exact planar_disk_centered_capped_of_probability

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_centered_capped

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

section PlanarCenter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A capped probability law with finite second moment becomes a centered
capped law after translating its mean to the origin. -/
theorem center_capped_law {α : Measure E} [IsProbabilityMeasure α] {c : ℝ≥0∞}
    (hcap : α ≤ c • (volume : Measure E)) (h₂ : Integrable (fun z : E => ‖z‖^2) α) :
    CenteredCappedLaw c (α.map (fun z : E => -(∫ x : E, x ∂α) + z)) := by
  let m := ∫ z : E, z ∂α
  let g (z : E) := -m+z
  let ω := c • (volume : Measure E)
  have hg : Measurable g := (continuous_const.add continuous_id).measurable
  have ih₁ : Integrable (fun z : E => ‖z‖) α := by
    apply ((integrable_const (1:ℝ)).add h₂).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖z‖‖ ≤ 1 + ‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)]
  have hi : Integrable (fun z : E => z) α :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ih₁
  change CenteredCappedLaw c (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have hpr : MeasurePreserving g (volume : Measure E) volume :=
      measurePreserving_add_left volume (-m)
    change α.map g ≤ ω
    exact (Measure.map_mono hcap hg).trans (by
      unfold ω
      rw [Measure.map_smul, hpr.map_eq])
  · apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
    change Integrable (fun z : E => ‖g z‖^2) α
    apply ((h₂.const_mul (2:ℝ)).add (integrable_const (2*‖m‖^2))).mono' (by fun_prop)
    refine Filter.Eventually.of_forall (fun z => ?_)
    change ‖‖g z‖^2‖ ≤ 2*‖z‖^2+2*‖m‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hz : ‖g z‖ ≤ ‖m‖+‖z‖ := by simpa [g] using norm_add_le (-m) z
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ ‖m‖+‖z‖+‖g z‖ by positivity),
      sq_nonneg (‖m‖-‖z‖)]
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ z : E, -m+z ∂α) = 0
    rw [integral_add (integrable_const _) hi, MeasureTheory.integral_const]
    simp [m]

theorem pairDistanceVariance_map_add_left (α : Measure E) [IsProbabilityMeasure α] (a : E) :
    pairDistanceVariance (α.map (fun z => a+z)) = pairDistanceVariance α := by
  let g (z : E) := a+z
  have hg : Measurable g := (continuous_const.add continuous_id).measurable
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  have hdist : ∀ p : E × E, g p.1 - g p.2 = p.1-p.2 := by
    intro p
    exact add_sub_add_left_eq_sub p.1 p.2 a
  change pairDistanceVariance (α.map g) = pairDistanceVariance α
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α)^2 =
   (∫ p : E × E, ‖p.1-p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖p.1-p.2‖ ∂α.prod α)^2
  simp only [hdist]

end PlanarCenter
end VarianceCut

#print axioms VarianceCut.center_capped_law
#print axioms VarianceCut.pairDistanceVariance_map_add_left

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

/-- Unit-disk optimality in the planar uncentered capped class, conditional only
on the scalar lower bound for the reference disk's mean pair distance. Equality
holds exactly when the competitor becomes the uniform disk after centering. -/
theorem planar_normalized_disk_optimality_of_mean_lower
    {α : Measure ℂ} [IsProbabilityMeasure α]
    (hc : α ≤ (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ))
    (h₂ : Integrable (fun z : ℂ => ‖z‖^2) α)
    (hmeanlo : 17/20 ≤ innerSpaceMean
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1))
      (((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1))) :
    let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
    pairDistanceVariance ν ≤ pairDistanceVariance α ∧
      (pairDistanceVariance ν = pairDistanceVariance α ↔
        α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z) = ν) := by
  let ν := ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let β := α.map (fun z : ℂ => -(∫ x : ℂ, x ∂α) + z)
  have hb : CenteredCappedLaw (ENNReal.ofReal Real.pi)⁻¹ β := center_capped_law hc h₂
  have hvariance : pairDistanceVariance β = pairDistanceVariance α :=
    pairDistanceVariance_map_add_left α _
  change pairDistanceVariance ν ≤ pairDistanceVariance α ∧
    (pairDistanceVariance ν = pairDistanceVariance α ↔ β = ν)
  by_cases hEq : β = ν
  · have hv : pairDistanceVariance ν = pairDistanceVariance α := by
      simpa only [hEq] using hvariance
    exact ⟨hv.le, fun _ => hEq, fun _ => hv⟩
  · have hlt := planar_disk_strict_optimality_of_mean_lower hb
        planar_normalized_disk_centered_capped hmeanlo hEq
    rw [hvariance] at hlt
    exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hEq h).elim⟩

end VarianceCut
#print axioms VarianceCut.planar_normalized_disk_optimality_of_mean_lower

namespace GeometricDistanceVariance
open MeasureTheory Set
theorem disk_ball_moment_integral (n : ℕ) :
    (∫ z : ℂ in Metric.ball 0 1, ‖z‖^n) = 2 * Real.pi / (n + 2) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := Iio (1 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let B : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  change (∫ p : ℝ × ℝ in B,
      p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p)) = _
  have hEq : (∫ p : ℝ × ℝ in B,
      p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in B, A.indicator (fun p => p.1 ^ (n+1)) p := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hz : (Complex.polarCoord.symm p) ∈ Metric.ball (0 : ℂ) 1 ↔ p ∈ A := by
      simp [A, Metric.mem_ball, dist_zero_right, abs_of_pos hp1]
    change p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => ‖z‖^n) (Complex.polarCoord.symm p) =
      A.indicator (fun p => p.1 ^ (n+1)) p
    by_cases hpa : p ∈ A
    · rw [indicator_of_mem hpa, indicator_of_mem (hz.mpr hpa)]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, pow_succ, mul_comm]
    · rw [indicator_of_notMem hpa, indicator_of_notMem (mt hz.mp hpa), smul_zero]
  rw [hEq, integral_indicator hA, Measure.restrict_restrict hA]
  have hab : A ∩ B = Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    simp [A, B, Set.prod_inter_prod, Iio_inter_Ioi]
  rw [hab, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : (∫ p : ℝ × ℝ, p.1 ^ (n + 1)
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)))) =
      (∫ r : ℝ in Ioo 0 1, r^(n+1)) * (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    simpa using (integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi)) (fun r => r^(n+1)) (fun _ => (1 : ℝ)))
  rw [heq, setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [show (∫ r : ℝ in Ioo 0 1, r^(n+1)) = ∫ r : ℝ in (0 : ℝ)..1, r^(n+1) by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]]
  rw [integral_pow]
  simp
  ring

end GeometricDistanceVariance


namespace PlanarDiskMoments

open MeasureTheory

noncomputable def lowerPolynomial (s : ℝ) :=
  (463/250)*s - (8623/6750)*s^2 + (1684/3375)*s^3 - (248/3375)*s^4

theorem lowerPolynomial_sq_le {x : ℝ} (hx : 0 ≤ x) :
    lowerPolynomial (x^2) ≤ x := by
  have heq : x - lowerPolynomial (x^2) =
      x*(x-1)^2*(2*x-3)^2*(1500+2222*x+1240*x^2+248*x^3)/13500 := by
    unfold lowerPolynomial
    ring
  have : 0 ≤ x - lowerPolynomial (x^2) := by rw [heq]; positivity
  linarith

theorem mean_lower_of_even_moments {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : X → ℝ) (hn : 0 ≤ᵐ[μ] d) (hI : Integrable d μ)
    (hi : ∀ n : ℕ, n ∈ Finset.Icc 1 4 → Integrable (fun x => d x ^ (2*n)) μ)
    (h2 : ∫ x, d x ^ 2 ∂μ = 1) (h4 : ∫ x, d x ^ 4 ∂μ = 5/3)
    (h6 : ∫ x, d x ^ 6 ∂μ = 7/2) (h8 : ∫ x, d x ^ 8 ∂μ = 42/5) :
    (85/100 : ℝ) < ∫ x, d x ∂μ := by
  have i2 : Integrable (fun x => d x ^ 2) μ := hi 1 (by decide)
  have i4 : Integrable (fun x => d x ^ 4) μ := hi 2 (by decide)
  have i6 : Integrable (fun x => d x ^ 6) μ := hi 3 (by decide)
  have i8 : Integrable (fun x => d x ^ 8) μ := hi 4 (by decide)
  let f₂ := fun x => (463/250 : ℝ) * d x ^ 2
  let f₄ := fun x => (8623/6750 : ℝ) * d x ^ 4
  let f₆ := fun x => (1684/3375 : ℝ) * d x ^ 6
  let f₈ := fun x => (248/3375 : ℝ) * d x ^ 8
  have ih₂ : Integrable f₂ μ := i2.const_mul _
  have ih₄ : Integrable f₄ μ := i4.const_mul _
  have ih₆ : Integrable f₆ μ := i6.const_mul _
  have ih₈ : Integrable f₈ μ := i8.const_mul _
  have hl : ∀ᵐ x ∂μ, ((f₂ - f₄ + f₆ - f₈) x) ≤ d x := by
    filter_upwards [hn] with x hx
    convert lowerPolynomial_sq_le hx using 1
    unfold lowerPolynomial f₂ f₄ f₆ f₈
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hh := integral_mono_ae (((ih₂.sub ih₄).add ih₆).sub ih₈) hI hl
  rw [integral_sub' ((ih₂.sub ih₄).add ih₆) ih₈,
      integral_add' (ih₂.sub ih₄) ih₆, integral_sub' ih₂ ih₄] at hh
  dsimp [f₂, f₄, f₆, f₈] at hh
  simp only [integral_const_mul, h2, h4, h6, h8] at hh
  linarith

end PlanarDiskMoments

open MeasureTheory ComplexConjugate Finset
open scoped ENNReal
namespace PlanarDiskMoments

noncomputable def disk : Set ℂ := Metric.ball 0 1
noncomputable abbrev diskV : Measure ℂ := volume.restrict disk

theorem mixed_rotation (j k : ℕ) (h : j ≠ k) :
    (∫ z, z^j * conj z^k ∂diskV) = 0 := by
  let t := Real.pi / ((j : ℝ) - k)
  let a := Circle.exp t
  let e := rotation a
  have hjk : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hreal : (j : ℝ) * t + -(k * t) = Real.pi := by
    dsimp [t]
    field_simp
    ring
  have ha : (a : ℂ)^j * conj (a : ℂ)^k = -1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul]
    change (↑(Circle.exp t ^ j * (Circle.exp t)⁻¹ ^ k) : ℂ) = -1
    rw [← Circle.exp_neg, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul, ← Circle.exp_add]
    rw [mul_neg, hreal, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hp : e ⁻¹' disk = disk := by
    ext z
    simp [disk, Metric.mem_ball, dist_zero_right]
  have hh := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z : ℂ => z^j * conj z^k) disk
  rw [hp] at hh
  change (∫ z, (e z)^j * conj (e z)^k ∂diskV) = _ at hh
  have hf (z : ℂ) : (e z)^j * conj (e z)^k = -(z^j * conj z^k) := by
    dsimp [e]
    simp only [map_mul, mul_pow]
    calc
      _ = ((a : ℂ)^j * conj (a : ℂ)^k) * (z^j * conj z^k) := by ring
      _ = _ := by rw [ha, neg_one_mul]
  simp_rw [hf, integral_neg] at hh
  exact CharZero.eq_neg_self_iff.mp hh.symm

theorem mixed_diagonal (j : ℕ) :
    (∫ z, z^j * conj z^j ∂diskV) = (Real.pi / (j + 1) : ℝ) := by
  have hf (z : ℂ) : z^j * conj z^j = ((‖z‖^(2*j) : ℝ) : ℂ) := by
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, ← pow_mul]
  simp_rw [hf, integral_complex_ofReal]
  unfold diskV disk
  rw [GeometricDistanceVariance.disk_ball_moment_integral]
  congr 1
  push_cast
  have hp : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
end PlanarDiskMoments

open MeasureTheory ComplexConjugate Finset
open scoped ENNReal
namespace PlanarDiskMoments

noncomputable def mon (j k : ℕ) (z : ℂ) := z^j * conj z^k
noncomputable def coef (n j k : ℕ) : ℂ :=
  (n.choose j : ℂ) * (n.choose k : ℂ) * (-1)^(n-j) * (-1)^(n-k)
noncomputable def term (n j k : ℕ) (z : ℂ × ℂ) : ℂ :=
  coef n j k * (mon j k z.1 * mon (n-j) (n-k) z.2)

theorem mon_integrable (j k : ℕ) : Integrable (mon j k) diskV := by
  unfold diskV disk
  apply IntegrableOn.mono_set (t := Metric.closedBall 0 1)
  · have hc : Continuous (mon j k) := by
      unfold mon
      fun_prop
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · exact Metric.ball_subset_closedBall

theorem term_integrable (n j k : ℕ) : Integrable (term n j k) (diskV.prod diskV) := by
  exact ((mon_integrable j k).mul_prod (mon_integrable (n-j) (n-k))).const_mul _

theorem expansion (n : ℕ) (x y : ℂ) :
    ((‖x-y‖^(2*n) : ℝ) : ℂ) =
      ∑ j ∈ range (n+1), ∑ k ∈ range (n+1), term n j k (x,y) := by
  rw [pow_mul, ← Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj,
    mul_pow, map_sub, sub_eq_add_neg x y, sub_eq_add_neg (conj x) (conj y),
    add_pow, add_pow, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  simp only [term, coef, mon]
  have hneg (u : ℂ) (r : ℕ) : (-u)^r = (-1 : ℂ)^r * u^r := by rw [← mul_pow, neg_one_mul]
  rw [hneg y (n-j), hneg (conj y) (n-k)]
  ring

theorem pair_disk_moment_complex (n : ℕ) :
    (∫ z : ℂ × ℂ, ((‖z.1-z.2‖^(2*n) : ℝ) : ℂ) ∂diskV.prod diskV) =
      ∑ j ∈ range (n+1),
        ((n.choose j : ℂ)^2 * (Real.pi / (j+1) : ℝ) *
            (Real.pi / ((↑(n-j) : ℝ)+1) : ℝ)) := by
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => term_integrable n j k))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum _ (fun k _ => term_integrable n j k)]
  rw [Finset.sum_eq_single j]
  · change (∫ z : ℂ × ℂ, coef n j j * (mon j j z.1 * mon (n-j) (n-j) z.2)
      ∂diskV.prod diskV) = _
    rw [integral_const_mul, integral_prod_mul]
    change coef n j j * ((∫ z, mon j j z ∂diskV) * ∫ z, mon (n-j) (n-j) z ∂diskV) = _
    unfold mon
    rw [mixed_diagonal, mixed_diagonal]
    unfold coef
    have he : ((-1 : ℂ) ^ (n-j))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    calc
      _ = (n.choose j : ℂ)^2 * (((-1 : ℂ) ^ (n-j))^2) *
        (Real.pi / (j+1) : ℝ) * (Real.pi / ((↑(n-j) : ℝ)+1) : ℝ) := by ring
      _ = _ := by rw [he, mul_one]
  · intro k hk hkj
    change (∫ z : ℂ × ℂ, coef n j k * (mon j k z.1 * mon (n-j) (n-k) z.2)
      ∂diskV.prod diskV) = _
    rw [integral_const_mul, integral_prod_mul]
    change coef n j k * ((∫ z, mon j k z ∂diskV) * ∫ z, mon (n-j) (n-k) z ∂diskV) = _
    rw [show (∫ z, mon j k z ∂diskV) = 0 from mixed_rotation j k hkj.symm, zero_mul, mul_zero]
  · intro h
    exact (h hj).elim

end PlanarDiskMoments

namespace PlanarDiskMoments

noncomputable abbrev uniformDisk : Measure ℂ := (ENNReal.ofReal Real.pi)⁻¹ • diskV

theorem pair_measure :
    uniformDisk.prod uniformDisk =
      ((ENNReal.ofReal Real.pi)⁻¹ * (ENNReal.ofReal Real.pi)⁻¹) • diskV.prod diskV := by
  rw [uniformDisk, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

theorem pair_integrable (n : ℕ) :
    Integrable (fun z : ℂ × ℂ => ‖z.1-z.2‖^n) (uniformDisk.prod uniformDisk) := by
  rw [pair_measure]
  apply Integrable.smul_measure
  · unfold diskV disk
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set
      (t := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)
    · have hc : Continuous (fun z : ℂ × ℂ => ‖z.1-z.2‖^n) := by fun_prop
      exact hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    · exact Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  · exact ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos))

theorem pair_disk_moment (n : ℕ) :
    (∫ z : ℂ × ℂ, ‖z.1-z.2‖^(2*n) ∂uniformDisk.prod uniformDisk) =
      (Real.pi⁻¹ * Real.pi⁻¹) * ∑ j ∈ range (n+1),
        ((n.choose j : ℝ)^2 * (Real.pi / (j+1)) *
            (Real.pi / ((↑(n-j) : ℝ)+1))) := by
  rw [pair_measure, integral_smul_measure]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le,
    smul_eq_mul]
  congr 1
  have h := pair_disk_moment_complex n
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  simpa only [integral_complex_ofReal] using h

theorem actual_planar_disk_mean_lower :
    (85/100 : ℝ) < ∫ z : ℂ × ℂ, ‖z.1-z.2‖ ∂uniformDisk.prod uniformDisk := by
  apply mean_lower_of_even_moments
  · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
  · simpa using pair_integrable 1
  · intro n _
    exact pair_integrable (2*n)
  all_goals
    first | rw [pair_disk_moment 1]
          | rw [pair_disk_moment 2]
          | rw [pair_disk_moment 3]
          | rw [pair_disk_moment 4]
    norm_num [Finset.sum_range_succ, Nat.choose_succ_succ]
    field_simp [Real.pi_ne_zero]
    ring

end PlanarDiskMoments

#print axioms PlanarDiskMoments.actual_planar_disk_mean_lower


end NativeLow
