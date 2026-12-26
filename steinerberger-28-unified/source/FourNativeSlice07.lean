import FourNativeSlice06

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

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def heightWeight (t : ℝ) : ℝ := (1-t^2)^(3/2:ℝ)
noncomputable def heightPrimitive (t : ℝ) : ℝ := (1-t^2)^(5/2:ℝ)
noncomputable def heightCumulative (t : ℝ) : ℝ := ∫ u in (-1:ℝ)..t, heightWeight u

theorem heightWeight_continuous : Continuous heightWeight := by
  unfold heightWeight
  exact (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)

theorem heightPrimitive_deriv (t : ℝ) :
    HasDerivAt heightPrimitive (-5*(t*heightWeight t)) t := by
  have hh := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)
  have he := (Real.hasDerivAt_rpow_const (x:=1-t^2) (p:=5/2) (Or.inr (by norm_num))).comp t hh
  have he' : HasDerivAt heightPrimitive
      ((5/2) * (1-t^2)^((5/2:ℝ)-1) * (0-(2:ℕ)*(id t)^(2-1)*1)) t := he
  convert he' using 1
  simp only [heightWeight, id_eq, Nat.cast_ofNat]
  norm_num
  ring

theorem heightCumulative_deriv (t : ℝ) :
    HasDerivAt heightCumulative (heightWeight t) t :=
  intervalIntegral.integral_hasDerivAt_right (heightWeight_continuous.intervalIntegrable _ _)
    heightWeight_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    heightWeight_continuous.continuousAt

theorem heightPrimitive_left : heightPrimitive (-1) = 0 := by
  norm_num [heightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num)]

theorem heightPrimitive_right : heightPrimitive 1 = 0 := by
  norm_num [heightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num)]

theorem integral_height_times_coordinate (a b : ℝ) :
    (∫ u in a..b, u*heightWeight u) = (heightPrimitive a-heightPrimitive b)/5 := by
  have hc : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have hD (t : ℝ) : HasDerivAt (fun x => heightPrimitive x / (-5)) (t*heightWeight t) t := by
    have he : (-5*(t*heightWeight t))/(-5) = t*heightWeight t := by ring
    rw [← he]
    exact (heightPrimitive_deriv t).div_const (-5)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hc.intervalIntegrable a b)]
  ring

theorem scalar_height_absolute_difference_profile {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    (∫ u in (-1:ℝ)..1, heightWeight u * |t-u|) =
      t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t := by
  have hf : Continuous (fun u : ℝ => heightWeight u * |t-u|) :=
    heightWeight_continuous.mul ((show Continuous (fun u : ℝ => t-u) by fun_prop).abs)
  have h₁ : (∫ u in (-1:ℝ)..t, heightWeight u*|t-u|) =
      ∫ u in (-1:ℝ)..t, t*heightWeight u-u*heightWeight u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    change heightWeight u*|t-u| = t*heightWeight u-u*heightWeight u
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    ring
  have h₂ : (∫ u in t..(1:ℝ), heightWeight u*|t-u|) =
      ∫ u in t..(1:ℝ), u*heightWeight u-t*heightWeight u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.2] at hu
    change heightWeight u*|t-u| = u*heightWeight u-t*heightWeight u
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    ring
  have hg : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have htw := heightWeight_continuous.const_mul t
  have hW := intervalIntegral.integral_add_adjacent_intervals
    (heightWeight_continuous.intervalIntegrable (μ := volume) (-1) t) (heightWeight_continuous.intervalIntegrable (μ := volume) t 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) t) (hf.intervalIntegrable t 1), h₁, h₂,
    intervalIntegral.integral_sub (htw.intervalIntegrable (-1) t) (hg.intervalIntegrable (-1) t),
    intervalIntegral.integral_sub (hg.intervalIntegrable t 1) (htw.intervalIntegrable t 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_height_times_coordinate, integral_height_times_coordinate,
    heightPrimitive_left, heightPrimitive_right]
  unfold heightCumulative
  rw [← hW]
  ring

end VarianceDFour

open MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace VarianceDFour

noncomputable def sphereVolumeFour : ℝ≥0∞ := (volume : Measure Space).toSphere univ

noncomputable def normalizedSphereFour : Measure Space :=
  (sphereVolumeFour⁻¹ • (volume : Measure Space).toSphere).map Subtype.val

theorem sphere_volume_four : sphereVolumeFour = ENNReal.ofReal (2*Real.pi^2) := by
  rw [sphereVolumeFour, Measure.toSphere_apply_univ, finrank_space, volume_four_ball_unit]
  rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (Nat.cast_nonneg 4)]
  congr 1
  norm_num
  ring

theorem normalized_sphere_four_probability : IsProbabilityMeasure normalizedSphereFour := by
  constructor
  rw [normalizedSphereFour, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, smul_eq_mul, ← sphereVolumeFour, sphere_volume_four]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) ENNReal.ofReal_ne_top

theorem normalized_sphere_four_ae_unit : ∀ᵐ z ∂normalizedSphereFour, ‖z‖ = 1 := by
  rw [normalizedSphereFour, ae_map_iff measurable_subtype_coe.aemeasurable]
  · exact Filter.Eventually.of_forall (fun θ => mem_sphere_zero_iff_norm.mp θ.2)
  · exact measurableSet_eq_fun continuous_norm.measurable measurable_const

theorem normalized_sphere_four_invariant (L : Space ≃ₗᵢ[ℝ] Space) :
    normalizedSphereFour.map L = normalizedSphereFour := by
  let V : Measure Space := volume
  have hL := L.continuous.measurable
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, normalizedSphereFour,
    Measure.map_apply measurable_subtype_coe (hL hU),
    Measure.map_apply measurable_subtype_coe hU,
    Measure.smul_apply, Measure.smul_apply,
    Measure.toSphere_apply' _ (measurable_subtype_coe (hL hU)),
    Measure.toSphere_apply' _ (measurable_subtype_coe hU)]
  congr 2
  have hset : Ioo (0:ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' (L ⁻¹' U) :
      Set (sphere (0:Space) 1))) =
      L ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' (Subtype.val ⁻¹' U :
        Set (sphere (0:Space) 1)))) := by
    ext x
    constructor
    · rintro ⟨r,hr,y,⟨θ,hθ,rfl⟩,rfl⟩
      let θ' : sphere (0:Space) 1 := ⟨L θ.1, by
        simp [L.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩
      refine ⟨r,hr,L θ.1,⟨θ',hθ,rfl⟩,?_⟩
      exact (L.map_smul r θ.1).symm
    · rintro ⟨r,hr,y,⟨θ,hθ,rfl⟩,hx⟩
      let θ' : sphere (0:Space) 1 := ⟨L.symm θ.1, by
        simp [L.symm.norm_map, mem_sphere_zero_iff_norm.mp θ.2]⟩
      refine ⟨r,hr,L.symm θ.1,⟨θ',?_,rfl⟩,?_⟩
      · change L (L.symm θ.1) ∈ U
        simpa using hθ
      · apply L.injective
        rw [L.map_smul, L.apply_symm_apply]
        exact hx
  rw [hset]
  apply L.measurePreserving.measure_preimage
  have hm : MeasurableSet (Subtype.val ⁻¹' U : Set (sphere (0:Space) 1)) :=
    measurable_subtype_coe hU
  let A : Set (sphere (0:Space) 1) := Subtype.val ⁻¹' U
  let r : Ioi (0:ℝ) := ⟨1,mem_Ioi.mpr one_pos⟩
  have hcone : Ioo (0:ℝ) 1 • (Subtype.val '' A) =
      Subtype.val '' (homeomorphUnitSphereProd Space ⁻¹' (A ×ˢ Iio r)) := by
    ext x
    constructor
    · rintro ⟨u,hu,y,⟨θ,hθ,rfl⟩,rfl⟩
      let q : sphere (0:Space) 1 × Ioi (0:ℝ) := (θ,⟨u,mem_Ioi.mpr hu.1⟩)
      refine ⟨(homeomorphUnitSphereProd Space).symm q, ?_, ?_⟩
      · change (homeomorphUnitSphereProd Space) ((homeomorphUnitSphereProd Space).symm q) ∈ A ×ˢ Iio r
        rw [Homeomorph.apply_symm_apply]
        exact ⟨hθ,hu.2⟩
      · rw [homeomorphUnitSphereProd_symm_apply_coe]
    · rintro ⟨y,hy,rfl⟩
      let q := homeomorphUnitSphereProd Space y
      have hq : q ∈ A ×ˢ Iio r := hy
      refine ⟨q.2.1, ⟨q.2.2,hq.2⟩, q.1.1, ⟨q.1,hq.1,rfl⟩, ?_⟩
      change q.2.1 • q.1.1 = y.1
      rw [← homeomorphUnitSphereProd_symm_apply_coe]
      exact congrArg Subtype.val ((homeomorphUnitSphereProd Space).symm_apply_apply y)
  apply MeasurableSet.nullMeasurableSet
  change MeasurableSet (Ioo (0:ℝ) 1 • (Subtype.val '' A))
  rw [hcone, (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image]
  exact (homeomorphUnitSphereProd Space).measurable (hm.prod measurableSet_Iio)

end VarianceDFour

open scoped RealInnerProductSpace
namespace VarianceDFour
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A short inward ray inside the unit ball. This holds for every starting
radius, including at the boundary. -/
theorem short_inward_ray_mem_unit_ball {e θ : E}
    (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1) {r s t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s)
    (ht : t = -⟪e, θ⟫)
    (hs : s < 2*t-t^2) :
    ‖r • e + s • θ‖ < 1 := by
  have hs1 : s < 1 := by nlinarith [sq_nonneg (1-t)]
  have hs2 : s < 2*t := by nlinarith [sq_nonneg t]
  have hsQ : s^2 < 1 := by nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
  have hsT : 1+s^2-2*s*t < 1 := by
    nlinarith [mul_pos hs0 (sub_pos.mpr hs2)]
  have hrQ : r^2 ≤ r := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hq : ‖r • e + s • θ‖^2 = r^2 + s^2 - 2*r*s*t := by
    rw [norm_add_sq_real, norm_smul, norm_smul, he, hθ,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_pos hs0, mul_one]
    rw [ht]
    ring
  have hc : (1-r)*s^2+r*(1+s^2-2*s*t) < 1 := by
    by_cases h : r=0
    · simpa [h] using hsQ
    · have hrp := lt_of_le_of_ne hr0 (Ne.symm h)
      nlinarith [mul_lt_mul_of_pos_left hsT hrp,
        mul_le_mul_of_nonneg_left hsQ.le (sub_nonneg.mpr hr1)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), hq]
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.short_inward_ray_mem_unit_ball

open MeasureTheory Set
namespace VarianceDFour

theorem square_root_cubic_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.sqrt (1+z) ≤ Real.sqrt 2 * (z^3-7*z^2+43*z+91)/128 := by
  let u : ℝ := (1-z)/2
  let q : ℝ := 1-u/2-u^2/8-u^3/16
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 1/2 := by dsimp [u]; linarith
  have hu2 : u^2 ≤ 1/4 := by
    have hh := pow_le_pow_left₀ hu0 hu1 2
    norm_num at hh
    exact hh
  have hu3 : u^3 ≤ 1/8 := by
    have hh := pow_le_pow_left₀ hu0 hu1 3
    norm_num at hh
    exact hh
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hh : q^2-(1-u) = u^4*(u^2+4*u+20)/256 := by dsimp [q]; ring
  have hp : 0 ≤ u^4*(u^2+4*u+20)/256 := by positivity
  have hs : Real.sqrt (1-u) ≤ q := (Real.sqrt_le_iff).2 ⟨hq,by linarith⟩
  have hw : 1+z=2*(1-u) := by dsimp [u]; ring
  rw [hw, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have he : Real.sqrt 2 * (z^3-7*z^2+43*z+91)/128 = Real.sqrt 2*q := by dsimp [q,u]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)

theorem sphere_cubic_constant_upper :
    Real.sqrt 2 * (2336/(2560*Real.pi) + 1715/2560) < (13582/10000:ℝ) := by
  have hS : Real.sqrt 2 < (1414214/1000000:ℝ) := by
    apply (Real.sqrt_lt' (by norm_num)).2
    norm_num
  have hπ : (3141592/1000000:ℝ) < Real.pi := by
    convert Real.pi_gt_d6 using 1
    norm_num
  have hf : 2336/(2560*Real.pi) ≤ 2336/(2560*(3141592/1000000:ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add_left hf (1715/2560:ℝ)) (Real.sqrt_nonneg (2:ℝ))
  refine hh.trans_lt ?_
  refine (mul_lt_mul_of_pos_right hS (by positivity)).trans ?_
  norm_num

end VarianceDFour
#print axioms VarianceDFour.sphere_cubic_constant_upper

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDFour
theorem weighted_radial_transverse_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Transverse in ball 0 R, f ‖z‖) =
      (4*Real.pi) * ∫ u : ℝ in (0:ℝ)..R, u^2*f u := by
  have hv : (volume : Measure Transverse).real (ball 0 1) = 4*Real.pi/3 := by
    rw [measureReal_def, volume_transverse_ball 1 zero_le_one, ENNReal.toReal_ofReal (by positivity), one_pow, mul_one]
  let F := (Iio R).indicator f
  have hEq : (∫ z : Transverse in ball 0 R, f ‖z‖) = ∫ z : Transverse, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Transverse => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Transverse) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Transverse) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, finrank_transverse, hv]
  norm_num only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u^2 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^2*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^2*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^2*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^2*F u = (Iio R).indicator (fun u => u^2*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring



theorem volume_transverse_ball_norm_pow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (∫ z : Transverse in ball 0 R, ‖z‖^k) = (4*Real.pi)*R^(k+3)/((k:ℝ)+3) := by
  rw [weighted_radial_transverse_ball_integral (fun u => u^k) hR]
  simp_rw [← pow_add]
  rw [integral_pow]
  simp only [show 2 + k + 1 = k + 3 by omega, Nat.cast_add, Nat.cast_ofNat]
  norm_num
  ring

theorem projected_even_radical_moment (k : ℕ) :
    (∫ p : Space, ‖p.fst‖^(2*k+1) ∂normalizedBallFour) =
      (8/(Real.pi*((2*k+1:ℕ)+3))) *
        ∫ t in (-1:ℝ)..1, (1-t^2)^(k+2) := by
  rw [normalizedBallFour, MeasureTheory.integral_smul_measure,
    volume_integral_unit_ball_slices _ (by fun_prop)]
  have hh : (∫ t : ℝ in Ioo (-1:ℝ) 1,
        ∫ z : Transverse in ball (0:Transverse) (Real.sqrt (1-t^2)),
          ‖(toSpace (z,t)).fst‖^(2*k+1)) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, (4*Real.pi/((2*k+1:ℕ)+3))*(1-t^2)^(k+2) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change (∫ z : Transverse in ball 0 (Real.sqrt (1-t^2)), ‖z‖^(2*k+1)) = _
    rw [volume_transverse_ball_norm_pow _ (Real.sqrt_nonneg _)]
    have ht' : |t| < 1 := abs_lt.mpr ht
    have hbase : 0 ≤ 1-t^2 := by nlinarith [abs_nonneg t, sq_abs t]
    rw [show 2*k+1+3=2*(k+2) by omega, pow_mul, Real.sq_sqrt hbase]
    push_cast
    ring
  rw [hh, MeasureTheory.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1), restrict_Ioo_eq_restrict_Ioc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity),
    smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
#print axioms VarianceDFour.projected_even_radical_moment

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFour

theorem sphere_moment_from_ball (f : Space → ℝ) (hcont : Continuous f) (k : ℕ)
    (hf : ∀ r : ℝ, 0 ≤ r → ∀ x : Space, f (r • x) = r^k*f x) :
    (∫ x : Space, f x ∂normalizedSphereFour) =
      ((k:ℝ)+4)/4 * (∫ x : Space, f x ∂normalizedBallFour) := by
  rw [normalizedSphereFour, integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, sphere_volume_four,
    normalizedBallFour, MeasureTheory.integral_smul_measure,
    integral_ball_homogeneous_eq_polar_product f k hf, finrank_space]
  norm_num only [Nat.reduceSub]
  rw [radial_polar_four_integral]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi^2 by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity),smul_eq_mul]
  have hk : (k:ℝ)+4 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero,hk]
  ring

theorem sphere_transverse_moment_odd (k : ℕ) :
    (∫ x : Space, ‖x.fst‖^(2*k+1) ∂normalizedSphereFour) =
      ((2*k+1:ℕ)+4)/4 * ((8/(Real.pi*((2*k+1:ℕ)+3))) *
        ∫ t in (-1:ℝ)..1, (1-t^2)^(k+2)) := by
  rw [sphere_moment_from_ball _ (by fun_prop) (2*k+1), projected_even_radical_moment]
  intro r hr x
  change ‖r • x.fst‖^(2*k+1) = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

end VarianceDFour
#print axioms VarianceDFour.sphere_moment_from_ball

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def heightIntegralPrimitive (t : ℝ) : ℝ :=
    t-4*t^3/3+6*t^5/5-4*t^7/7+t^9/9

theorem heightIntegralPrimitive_deriv (t : ℝ) :
    HasDerivAt heightIntegralPrimitive ((1-t^2)^4) t := by
  have h := hasDerivAt_id t
  have h' := (((h.sub (((h.pow 3).const_mul 4).div_const 3)).add
      (((h.pow 5).const_mul 6).div_const 5)).sub
      (((h.pow 7).const_mul 4).div_const 7)).add ((h.pow 9).div_const 9)
  convert h' using 1 <;> try rfl
  norm_num
  ring

theorem height_combined_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t * heightPrimitive t) = 256/315 := by
  have he : (∫ t in (-1:ℝ)..1, heightWeight t * heightPrimitive t) =
      ∫ t in (-1:ℝ)..1, (1-t^2)^4 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    have hp : 0 ≤ 1-t^2 := by nlinarith [abs_nonneg t, sq_abs t]
    unfold heightWeight heightPrimitive
    change (1-t^2)^(3/2:ℝ)*(1-t^2)^(5/2:ℝ) = (1-t^2)^4
    rw [← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num),
      show (3/2:ℝ)+5/2=4 by norm_num]
    norm_cast
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => heightIntegralPrimitive_deriv t)
    ((show Continuous (fun t : ℝ => (1-t^2)^4) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [heightIntegralPrimitive]

theorem double_height_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t *
      (t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t)) =
      1024/1575 := by
  have hc : Continuous (fun x : ℝ => x*heightWeight x) := continuous_id.mul heightWeight_continuous
  have hH : Continuous heightCumulative :=
    continuous_iff_continuousAt.mpr (fun t => (heightCumulative_deriv t).continuousAt)
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) hH.continuousOn hP.continuousOn
    (fun x _ => heightCumulative_deriv x) (fun x _ => heightPrimitive_deriv x)
    (heightWeight_continuous.intervalIntegrable _ _) ((hc.const_mul (-5)).intervalIntegrable _ _)
  rw [heightPrimitive_left, heightPrimitive_right, mul_zero, mul_zero, sub_self,
    zero_sub, height_combined_integral] at hb
  have hB :
      (∫ t in (-1:ℝ)..1, heightCumulative t * (-5*(t*heightWeight t))) =
      -5 * ∫ t in (-1:ℝ)..1, (t*heightWeight t)*heightCumulative t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hB] at hb
  have he : (∫ t in (-1:ℝ)..1, heightWeight t *
      (t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t)) =
      ∫ t in (-1:ℝ)..1, (2*((t*heightWeight t)*heightCumulative t) -
        heightCumulative 1*(t*heightWeight t)) + (2/5)*(heightWeight t*heightPrimitive t) := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  let f₁ (t : ℝ) := 2*((t*heightWeight t)*heightCumulative t)
  let f₂ (t : ℝ) := heightCumulative 1*(t*heightWeight t)
  let f₃ (t : ℝ) := (2/5)*(heightWeight t*heightPrimitive t)
  have hi₁ : IntervalIntegrable f₁ volume (-1) 1 := ((hc.mul hH).const_mul 2).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable f₂ volume (-1) 1 := (hc.const_mul _).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable f₃ volume (-1) 1 :=
    ((heightWeight_continuous.mul hP).const_mul (2/5)).intervalIntegrable _ _
  rw [he]
  change (∫ t in (-1:ℝ)..1, (f₁ t-f₂ t)+f₃ t) = _
  rw [intervalIntegral.integral_add (hi₁.sub hi₂) hi₃, intervalIntegral.integral_sub hi₁ hi₂]
  unfold f₁ f₂ f₃
  rw [
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_height_times_coordinate,
    heightPrimitive_left,heightPrimitive_right,height_combined_integral]
  linarith

end VarianceDFour
#print axioms VarianceDFour.double_height_integral

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour
theorem mean_abs_coordinate_four :
    (∫ x : Space, |x.snd| ∂normalizedBallFour) = 16/(15*Real.pi) := by
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => |t|) (by fun_prop)]
  have h := scalar_height_absolute_difference_profile (t := 0)
    (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  have ho : (∫ u in (-1:ℝ)..1, heightWeight u*|u|) = 2/5 := by
    simpa [heightPrimitive, abs_neg] using h
  change (8/(3*Real.pi)) * (∫ u in (-1:ℝ)..1, heightWeight u*|u|) = _
  rw [ho]
  field_simp [Real.pi_ne_zero]
  ring
theorem mean_abs_coordinate_diff_four :
    (∫ p : Space × Space, |p.1.snd-p.2.snd| ∂normalizedBallFour.prod normalizedBallFour) = 65536/(14175*Real.pi^2) := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  have hI : Integrable (fun p : Space × Space => |p.1.snd-p.2.snd|) (ν.prod ν) := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    have hμ : ∀ᵐ z ∂ν, z.snd ∈ Ioo (-1:ℝ) 1 := by
      filter_upwards [normalized_ball_four_ae_unit] with z hz
      exact ((slice_mem_unit_ball z.fst z.snd).mp hz).1
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ, measurePreserving_snd.quasiMeasurePreserving.ae hμ] with p h₁ h₂
    change ‖|p.1.snd-p.2.snd|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    exact ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  rw [integral_prod _ hI]
  let c : ℝ := 8/(3*Real.pi)
  let f (t : ℝ) := t*(2*heightCumulative t-heightCumulative 1)+(2/5)*heightPrimitive t
  have hEq :
      (∫ x : Space, ∫ y : Space, |x.snd-y.snd| ∂ν ∂ν) = ∫ x : Space, c*f x.snd ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [normalized_ball_four_ae_unit] with x hx
    have hx' : x.snd ∈ Icc (-1:ℝ) 1 := by
      have h := ((slice_mem_unit_ball x.fst x.snd).mp hx).1
      exact ⟨h.1.le,h.2.le⟩
    change (∫ y : Space, |x.snd-y.snd| ∂normalizedBallFour) = c*f x.snd
    rw [vertical_integral_normalized_ball_four (fun u : ℝ => |x.snd-u|) (by fun_prop)]
    change c * (∫ u in (-1:ℝ)..1, heightWeight u*|x.snd-u|) = c*f x.snd
    rw [scalar_height_absolute_difference_profile hx']
  rw [hEq, MeasureTheory.integral_const_mul]
  have hH : Continuous heightCumulative :=
    continuous_iff_continuousAt.mpr (fun t => (heightCumulative_deriv t).continuousAt)
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hf : Continuous f := by unfold f; fun_prop
  change c*(∫ x : Space, f x.snd ∂normalizedBallFour) = _
  rw [vertical_integral_normalized_ball_four f hf]
  change c*(c*(∫ t in (-1:ℝ)..1, heightWeight t * f t)) = _
  rw [show (∫ t in (-1:ℝ)..1, heightWeight t * f t) = 1024/1575 from double_height_integral]
  unfold c
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFour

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

theorem mean_abs_projection_four (w : Space) :
    (∫ x : Space, |⟪w,x⟫| ∂normalizedBallFour) = (16/(15*Real.pi):ℝ)*‖w‖ := by
  let ν := normalizedBallFour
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
      rw [show ν.map L = normalizedBallFour from normalized_ball_four_invariant L,
        mean_abs_coordinate_four, mul_comm]

theorem mean_abs_projection_diff_four (w : Space) :
    (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂normalizedBallFour.prod normalizedBallFour) =
        (65536/(14175*Real.pi^2):ℝ)*‖w‖ := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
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
    rw [show ν.map L = ν from normalized_ball_four_invariant L]
  change (∫ p : Space × Space, |⟪w,p.1-p.2⟫| ∂ν.prod ν) = _
  simp_rw [hl, MeasureTheory.integral_const_mul]
  have hEq : (∫ p : Space × Space, |(L p.1).snd-(L p.2).snd| ∂ν.prod ν) =
      ∫ p : Space × Space, |p.1.snd-p.2.snd| ∂(ν.prod ν).map g := by
    have hc : Continuous (fun p : Space × Space => |p.1.snd-p.2.snd|) := by fun_prop
    rw [integral_map hg.aemeasurable hc.aestronglyMeasurable]
    rfl
  rw [hEq, hgν, show ν = normalizedBallFour from rfl, mean_abs_coordinate_diff_four, mul_comm]

theorem normalized_ball_four_pair_mean :
    (∫ p : Space × Space, ‖p.1-p.2‖ ∂normalizedBallFour.prod normalizedBallFour) = 16384/(4725*Real.pi) := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  let f (p : Space × (Space × Space)) := |⟪p.1, p.2.1-p.2.2⟫|
  have hf : Integrable f (ν.prod (ν.prod ν)) := by
    apply (integrable_const (2:ℝ)).mono' (by unfold f; fun_prop)
    have hμ : ∀ᵐ z ∂ν, ‖z‖ < 1 := by
      filter_upwards [normalized_ball_four_ae_unit] with z hz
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
  have hA : (∫ p, f p ∂ν.prod (ν.prod ν)) = (65536/(14175*Real.pi^2):ℝ)*(4/5) := by
    rw [hg₁]
    change (∫ x : Space, (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) ∂ν) = _
    have hh (x : Space) : (∫ p : Space × Space, |⟪x,p.1-p.2⟫| ∂ν.prod ν) =
        (65536/(14175*Real.pi^2):ℝ)*‖x‖ := mean_abs_projection_diff_four x
    simp_rw [hh, MeasureTheory.integral_const_mul]
    have h := radial_moment_normalized_ball_four 1
    norm_num at h
    exact congrArg ((65536/(14175*Real.pi^2):ℝ)*·) h
  have hB : (∫ p, f p ∂ν.prod (ν.prod ν)) =
      (16/(15*Real.pi):ℝ)*(∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) := by
    rw [hg₂]
    change (∫ p : Space × Space, (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) ∂ν.prod ν) = _
    have hh (p : Space × Space) : (∫ x : Space, |⟪x,p.1-p.2⟫| ∂ν) =
        (16/(15*Real.pi):ℝ)*‖p.1-p.2‖ := by
      simp_rw [real_inner_comm (p.1-p.2)]
      exact mean_abs_projection_four (p.1-p.2)
    simp_rw [hh, MeasureTheory.integral_const_mul]
  change (∫ p : Space × Space, ‖p.1-p.2‖ ∂ν.prod ν) = _
  have hp : 0 < (16/(15*Real.pi):ℝ) := by positivity
  apply mul_left_cancel₀ hp.ne'
  rw [hB.symm.trans hA]
  field_simp [Real.pi_ne_zero]
  ring

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_pair_mean

end NativeLow
