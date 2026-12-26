import FourNativeSlice07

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


open MeasureTheory Set Metric intervalIntegral
open scoped RealInnerProductSpace
namespace VarianceDFour

theorem heightWeight_primitive_mul (t : ℝ) :
    HasDerivAt (fun x : ℝ => x*heightPrimitive x)
      (heightPrimitive t - 5*t^2*heightWeight t) t := by
  convert ((hasDerivAt_id t).mul (heightPrimitive_deriv t)) using 1 <;> try rfl
  change heightPrimitive t-5*t^2*heightWeight t = 1*heightPrimitive t+t*(-5*(t*heightWeight t))
  ring

theorem heightPrimitive_eq_mul_weight {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    heightPrimitive t = (1-t^2)*heightWeight t := by
  have hz : 0 ≤ 1-t^2 := by
    have hh : |t| ≤ 1 := abs_le.mpr ht
    nlinarith [abs_nonneg t, sq_abs t]
  unfold heightPrimitive heightWeight
  rw [show (5/2:ℝ)=1+3/2 by norm_num,
    Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num), Real.rpow_one]

theorem normalized_ball_four_height_square :
    (∫ x : Space, x.snd^2 ∂normalizedBallFour) = 1/6 := by
  let ν := normalizedBallFour
  let _ : IsProbabilityMeasure ν := normalized_ball_four_probability
  let c : ℝ := 8/(3*Real.pi)
  have hm := vertical_integral_normalized_ball_four (fun _ : ℝ => (1:ℝ)) continuous_const
  have hnorm : c*(∫ t in (-1:ℝ)..1, heightWeight t) = 1 := by
    change (∫ _ : Space, (1:ℝ) ∂ν) = c*∫ t in (-1:ℝ)..1, heightWeight t * 1 at hm
    simpa using hm.symm
  have hP : Continuous heightPrimitive :=
    continuous_iff_continuousAt.mpr (fun t => (heightPrimitive_deriv t).continuousAt)
  have hw : Continuous (fun t : ℝ => t^2*heightWeight t) := (continuous_id.pow 2).mul heightWeight_continuous
  have hcon : Continuous (fun t => heightPrimitive t - 5*t^2*heightWeight t) := by
    convert hP.sub (hw.const_mul 5) using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hI : (∫ t in (-1:ℝ)..1, heightPrimitive t - 5*t^2*heightWeight t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => heightWeight_primitive_mul t)
      (hcon.intervalIntegrable (-1) 1),
      heightPrimitive_left,heightPrimitive_right]
    ring
  have he : (∫ t in (-1:ℝ)..1, heightPrimitive t - 5*t^2*heightWeight t) =
      ∫ t in (-1:ℝ)..1, heightWeight t - 6*(t^2*heightWeight t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at ht
    change heightPrimitive t - 5*t^2*heightWeight t = _
    rw [heightPrimitive_eq_mul_weight ht]
    ring
  rw [he, intervalIntegral.integral_sub (heightWeight_continuous.intervalIntegrable (-1) 1)
    ((hw.const_mul 6).intervalIntegrable (-1) 1), intervalIntegral.integral_const_mul] at hI
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => t^2) (by fun_prop)]
  change c * (∫ t in (-1:ℝ)..1, heightWeight t*t^2) = _
  simp_rw [mul_comm (heightWeight _)]
  nlinarith [congrArg (c * ·) hI]

theorem sphere_height_square :
    (∫ x : Space, x.snd^2 ∂normalizedSphereFour) = 1/4 := by
  rw [sphere_moment_from_ball _ (by fun_prop) 2, normalized_ball_four_height_square]
  · norm_num
  · intro r hr x
    change (r*x.snd)^2 = r^2*x.snd^2
    ring

theorem sphere_height_abs :
    (∫ x : Space, |x.snd| ∂normalizedSphereFour) = 4/(3*Real.pi) := by
  rw [sphere_moment_from_ball _ (by fun_prop) 1, mean_abs_coordinate_four]
  · norm_num
    ring
  · intro r hr x
    change |r*x.snd| = r^1*|x.snd|
    rw [abs_mul, abs_of_nonneg hr, pow_one]

end VarianceDFour
#print axioms VarianceDFour.sphere_height_square
#print axioms VarianceDFour.sphere_height_abs

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

theorem integral_two_height_polynomial :
    (∫ t in (-1:ℝ)..1, (1-t^2)^2) = 16/15 := by
  let F (t : ℝ) := t-2*t^3/3+t^5/5
  have hD (t : ℝ) : HasDerivAt F ((1-t^2)^2) t := by
    have h := hasDerivAt_id t
    convert (h.sub (((h.pow 3).const_mul 2).div_const 3)).add ((h.pow 5).div_const 5) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => (1-t^2)^2) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [F]

theorem integral_three_height_polynomial :
    (∫ t in (-1:ℝ)..1, (1-t^2)^3) = 32/35 := by
  let F (t : ℝ) := t-t^3+3*t^5/5-t^7/7
  have hD (t : ℝ) : HasDerivAt F ((1-t^2)^3) t := by
    have h := hasDerivAt_id t
    convert ((h.sub (h.pow 3)).add (((h.pow 5).const_mul 3).div_const 5)).sub
      ((h.pow 7).div_const 7) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => (1-t^2)^3) by fun_prop).intervalIntegrable (-1) 1)]
  norm_num [F]

theorem sphere_transverse_first :
    (∫ x : Space, ‖x.fst‖ ∂normalizedSphereFour) = 8/(3*Real.pi) := by
  have h := sphere_transverse_moment_odd 0
  norm_num [integral_two_height_polynomial] at h
  rw [h]
  ring

theorem sphere_transverse_cube :
    (∫ x : Space, ‖x.fst‖^3 ∂normalizedSphereFour) = 32/(15*Real.pi) := by
  have h := sphere_transverse_moment_odd 1
  norm_num [integral_three_height_polynomial] at h
  rw [h]
  ring

theorem sphere_transverse_square :
    (∫ x : Space, ‖x.fst‖^2 ∂normalizedSphereFour) = 3/4 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have hEq : (fun x : Space => ‖x.fst‖^2) =ᵐ[σ] fun x => 1-x.snd^2 := by
    filter_upwards [normalized_sphere_four_ae_unit] with x hx
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at h
    linarith
  have h₂ : Integrable (fun x : Space => x.snd^2) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with x hx
    have h := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ‖x.fst‖]
  rw [MeasureTheory.integral_congr_ae hEq, MeasureTheory.integral_sub (integrable_const _) h₂,
    show (∫ x : Space, x.snd^2 ∂σ) = 1/4 from sphere_height_square]
  norm_num [MeasureTheory.integral_const, probReal_univ]

end VarianceDFour
#print axioms VarianceDFour.sphere_transverse_cube

namespace VarianceDFour

theorem regularized_radial_density_lower {ε s : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) (hs : 1/100 ≤ s) :
    (9/10:ℝ) ≤ s^3*(s^2+ε)^(-3/2:ℝ) := by
  have hs0 : 0 < s := by linarith
  have hsq : (1/10000:ℝ) ≤ s^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hs 2
    norm_num at h
    exact h
  have hB : s^2+ε ≤ (101/100:ℝ)*s^2 := by linarith
  have hmono := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < s^2+ε)
    hB (by norm_num : (-3/2:ℝ) ≤ 0)
  have hrpow : (s^2)^(-3/2:ℝ) = (s^3)⁻¹ := by
    rw [← Real.rpow_natCast_mul hs0.le, show (2:ℕ)*(-3/2:ℝ) = -(3:ℕ) by norm_num,
      Real.rpow_neg hs0.le, Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 101/100) (sq_nonneg s), hrpow] at hmono
  have h := mul_le_mul_of_nonneg_left hmono (pow_nonneg hs0.le 3)
  have hcancel : s^3*((101/100:ℝ)^(-3/2:ℝ)*(s^3)⁻¹) = (101/100:ℝ)^(-3/2:ℝ) := by
    field_simp [hs0.ne']
  rw [hcancel] at h
  have hbound : (9/10:ℝ) ≤ (101/100:ℝ)^(-3/2:ℝ) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 101/100)
      (by norm_num : (-2:ℝ) ≤ -3/2)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 101/100), Real.rpow_two] at hh
    exact (by norm_num : (9/10:ℝ) ≤ ((101/100:ℝ)^2)⁻¹).trans hh
  exact hbound.trans h

end VarianceDFour
#print axioms VarianceDFour.regularized_radial_density_lower

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
namespace VarianceDFour
open VarianceCut

theorem sphere_axis_pair_symmetrized {x : Space} (hx : ‖x‖ = 1) :
    (‖axis 1-x‖ + ‖axis 1+x‖)/2 = Real.sqrt (1+‖x.fst‖) := by
  have ha : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have hn := WithLp.prod_norm_sq_eq_of_L2 x
  rw [hx, Real.norm_eq_abs, sq_abs] at hn
  have hm : ‖axis 1-x‖^2 = 2-2*x.snd := by
    rw [norm_sub_sq_real, ha, hx, axis_inner]
    ring
  have hp : ‖axis 1+x‖^2 = 2+2*x.snd := by
    rw [norm_add_sq_real, ha, hx, axis_inner]
    ring
  have hprod : ‖axis 1-x‖*‖axis 1+x‖ = 2*‖x.fst‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hm,hp,mul_pow]
    nlinarith
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [hm,hp,hprod]

theorem normalized_sphere_four_pair_mean_bound :
    innerSpaceMean normalizedSphereFour normalizedSphereFour < 13582/10000 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let e := axis 1
  let Z (x : Space) := ‖x.fst‖
  have he : ‖e‖ = 1 := by simpa [e] using norm_axis 1
  have hσ := normalized_sphere_four_ae_unit
  have hZ : ∀ᵐ x ∂σ, Z x ≤ 1 := by
    filter_upwards [hσ] with x hx
    have hn := WithLp.prod_norm_sq_eq_of_L2 x
    rw [hx, Real.norm_eq_abs, sq_abs] at hn
    dsimp [Z]
    nlinarith [norm_nonneg x.fst, sq_nonneg x.snd]
  have hσ₁ : Integrable (fun x : Space => ‖x‖) σ :=
    (integrable_const (1:ℝ)).congr (hσ.mono fun _ hx => hx.symm)
  have hM : innerSpaceMean σ σ = distancePotential σ e := by
    rw [← potential_integral σ σ hσ₁ hσ₁]
    have hp : (fun x => distancePotential σ x) =ᵐ[σ] fun _ => distancePotential σ e := by
      filter_upwards [hσ] with x hx
      exact potential_eq_of_norm_eq σ normalized_sphere_four_invariant (hx.trans he.symm)
    rw [MeasureTheory.integral_congr_ae hp]
    simp
  have hneg : (∫ x : Space, ‖e+x‖ ∂σ) = ∫ x : Space, ‖e-x‖ ∂σ := by
    let neg : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have h := normalized_sphere_four_invariant neg
    have hm : (∫ x : Space, ‖e-x‖ ∂σ.map neg) = ∫ x : Space, ‖e+x‖ ∂σ := by
      rw [integral_map neg.continuous.measurable.aemeasurable (by fun_prop)]
      simp [neg, sub_eq_add_neg]
    exact hm.symm.trans (by rw [show σ.map neg = σ from h])
  have hi₁ := integrable_potential_slice σ e hσ₁
  have hi₂ : Integrable (fun x : Space => ‖e+x‖) σ := by
    apply (integrable_const (2:ℝ)).mono' (by fun_prop)
    filter_upwards [hσ] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_add_le e x).trans (by rw [he,hx]; norm_num)
  have hSym : (∫ x : Space, Real.sqrt (1+Z x) ∂σ) = distancePotential σ e := by
    have hs : (fun x : Space => Real.sqrt (1+Z x)) =ᵐ[σ]
        fun x => (‖e-x‖+‖e+x‖)/2 := by
      filter_upwards [hσ] with x hx
      exact (sphere_axis_pair_symmetrized hx).symm
    rw [MeasureTheory.integral_congr_ae hs, MeasureTheory.integral_div,
      MeasureTheory.integral_add hi₁ hi₂, hneg]
    unfold distancePotential
    ring
  have hZI (k : ℕ) : Integrable (fun x : Space => Z x ^ k) σ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold Z; fun_prop)
    filter_upwards [hZ] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← one_pow k]
    exact pow_le_pow_left₀ (norm_nonneg _) hx k
  have hSQ : Integrable (fun x : Space => Real.sqrt (1+Z x)) σ := by
    apply (integrable_const (2:ℝ)).mono' (by unfold Z; fun_prop)
    filter_upwards [hZ] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  let Q (x : Space) := Z x^3 - 7*Z x^2 + 43*Z x + 91
  have hQI : Integrable Q σ := by
    have hZ' : Integrable Z σ := by simpa using hZI 1
    exact (((hZI 3).sub ((hZI 2).const_mul 7)).add (hZ'.const_mul 43)).add (integrable_const _)
  have hC := integral_mono_ae hSQ ((hQI.const_mul (Real.sqrt 2)).div_const 128)
    (hZ.mono (fun x hx => square_root_cubic_upper (norm_nonneg _) hx))
  have hQv : (∫ x, Q x ∂σ) = 128*(2336/(2560*Real.pi)+1715/2560) := by
    have hZ' : Integrable Z σ := by simpa using hZI 1
    let g₁ (x : Space) := Z x^3
    let g₂ (x : Space) := 7*Z x^2
    let g₃ (x : Space) := 43*Z x
    have hg₁ : Integrable g₁ σ := hZI 3
    have hg₂ : Integrable g₂ σ := (hZI 2).const_mul 7
    have hg₃ : Integrable g₃ σ := hZ'.const_mul 43
    change (∫ x : Space, (g₁-g₂+g₃) x+(fun _ : Space => (91:ℝ)) x ∂σ) = _
    rw [MeasureTheory.integral_add ((hg₁.sub hg₂).add hg₃) (integrable_const _)]
    change (∫ x : Space, (g₁-g₂) x+g₃ x ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [MeasureTheory.integral_add (hg₁.sub hg₂) hg₃]
    change (∫ x : Space, g₁ x-g₂ x ∂σ) + (∫ x, g₃ x ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [MeasureTheory.integral_sub hg₁ hg₂]
    unfold g₁ g₂ g₃
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    change (∫ x : Space, ‖x.fst‖^3 ∂σ) - 7*(∫ x : Space, ‖x.fst‖^2 ∂σ)
      + 43*(∫ x : Space, ‖x.fst‖ ∂σ) + ∫ _ : Space, (91:ℝ) ∂σ = _
    rw [sphere_transverse_cube,sphere_transverse_square,sphere_transverse_first]
    simp
    ring
  rw [hSym,MeasureTheory.integral_div,MeasureTheory.integral_const_mul,hQv] at hC
  have hC' : distancePotential σ e ≤ Real.sqrt 2 * (2336/(2560*Real.pi)+1715/2560) := by
    calc
      _ ≤ (Real.sqrt 2 * (128*(2336/(2560*Real.pi)+1715/2560)))/128 := hC
      _ = _ := by ring
  rw [show normalizedSphereFour=σ from rfl,hM]
  exact hC'.trans_lt sphere_cubic_constant_upper

end VarianceDFour
#print axioms VarianceDFour.normalized_sphere_four_pair_mean_bound

open MeasureTheory Set
namespace VarianceDFour
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem distance_mean_map_scale (α : Measure E) [IsProbabilityMeasure α] {r : ℝ} (hr : 0 < r) :
    innerSpaceMean (α.map (fun z : E => r • z)) (α.map (fun z : E => r • z)) =
      r*innerSpaceMean α α := by
  let g (z : E) := r • z
  have hg : Measurable g := by unfold g; fun_prop
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  change innerSpaceMean (α.map g) (α.map g) = _
  unfold innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop)]
  have hdist (p : E × E) : ‖g p.1-g p.2‖ = r*‖p.1-p.2‖ := by
    change ‖r • p.1-r • p.2‖ = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  change (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α) = _
  simp_rw [hdist, MeasureTheory.integral_const_mul]

theorem variance_lower_from_sphere_reference
    (hd : 4 ≤ Module.finrank ℝ E) (μ σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ₁ : Integrable (fun x : E => ‖x‖) μ)
    (hμ₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hμc : (∫ x : E, x ∂μ) = 0)
    (hq : 0 < ∫ x : E, ‖x‖^2 ∂μ)
    (hσ : ∀ L : E ≃ₗᵢ[ℝ] E, σ.map L = σ)
    (hsph : ∀ᵐ x ∂σ, ‖x‖ = 1)
    {b : ℝ} (hb : 0 < b) (hbσ : innerSpaceMean σ σ ≤ b) :
    (2/b^2-1)*(innerSpaceMean μ μ)^2 ≤ pairDistanceVariance μ := by
  let q := ∫ x : E, ‖x‖^2 ∂μ
  let r := Real.sqrt q
  let g (x : E) := r⁻¹ • x
  have hr : 0 < r := Real.sqrt_pos.mpr hq
  have hrsq : r^2=q := Real.sq_sqrt hq.le
  have hI : 0 < r⁻¹ := inv_pos.mpr hr
  have hg : Measurable g := by unfold g; fun_prop
  let _ := μ.isProbabilityMeasure_map hg.aemeasurable
  have hScaled₁ : Integrable (fun x : E => ‖x‖) (μ.map g) := by
    apply (integrable_map_measure (f:=g) (g:=fun x : E => ‖x‖)
      continuous_norm.aestronglyMeasurable hg.aemeasurable).2
    change Integrable (fun x : E => ‖r⁻¹ • x‖) μ
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hI] using hμ₁.const_mul r⁻¹
  have hScaled₂ : Integrable (fun x : E => ‖x‖^2) (μ.map g) := by
    apply (integrable_map_measure (f:=g) (g:=fun x : E => ‖x‖^2)
      ((continuous_norm.pow 2).aestronglyMeasurable) hg.aemeasurable).2
    change Integrable (fun x : E => ‖r⁻¹ • x‖^2) μ
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hI,mul_pow] using hμ₂.const_mul ((r⁻¹)^2)
  have hScaledq : (∫ x : E, ‖x‖^2 ∂μ.map g) = 1 := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    simp only [g,norm_smul,Real.norm_eq_abs,abs_of_pos hI,mul_pow,MeasureTheory.integral_const_mul]
    change (r⁻¹)^2*q=1
    rw [← hrsq, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hM := (spherical_mean_dominates_unit_second_moment hd (μ.map g) σ hScaled₁ hScaled₂ hScaledq hσ hsph).trans hbσ
  rw [show μ.map g = μ.map (fun x : E => r⁻¹ • x) from rfl, distance_mean_map_scale μ hI] at hM
  have hM' : innerSpaceMean μ μ ≤ r*b := by
    have hh := mul_le_mul_of_nonneg_left hM hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hh
  have hM0 : 0 ≤ innerSpaceMean μ μ := integral_nonneg (fun _ => norm_nonneg _)
  have hMsq := pow_le_pow_left₀ hM0 hM' 2
  rw [mul_pow, hrsq] at hMsq
  have hf2 : (2/b^2)*(innerSpaceMean μ μ)^2 ≤ 2*q := by
    have he := mul_le_mul_of_nonneg_left hMsq (show 0 ≤ 2/b^2 by positivity)
    have heq : (2/b^2)*(q*b^2)=2*q := by field_simp [hb.ne']
    exact he.trans_eq heq
  unfold pairDistanceVariance
  rw [centered_pair_square μ hμ₁ hμ₂ hμc]
  change (2/b^2-1)*(innerSpaceMean μ μ)^2 ≤ 2*q-(innerSpaceMean μ μ)^2
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.variance_lower_from_sphere_reference

open MeasureTheory Set Metric Filter intervalIntegral
open scoped ENNReal
namespace VarianceDFour

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem integrable_polar_volume_iff (f : E → ℝ) :
    Integrable f (volume : Measure E) ↔
      Integrable (fun q : sphere (0:E) 1 × Ioi (0:ℝ) => f (q.2.1 • q.1.1))
        ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let F : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ := fun q => f (q.2.1 • q.1.1)
  have he (x : ({(0:E)}ᶜ : Set E)) : F (homeomorphUnitSphereProd E x) = f x.1 := by
    unfold F
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (g := F) (Homeomorph.measurableEmbedding _)
  nth_rw 1 [← restrict_compl_singleton (μ := (volume : Measure E)) 0]
  rw [← IntegrableOn, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  simpa only [Function.comp_def, he] using h

theorem integral_radial_four (f : ℝ → ℝ) :
    (∫ q : Ioi (0:ℝ), f q.1 ∂Measure.volumeIoiPow 3) =
      ∫ r : ℝ in Ioi 0, r^3*f r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^3) • f r)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change Real.toNNReal (r^3) • f r = r^3*f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem integrable_radial_four_iff (f : ℝ → ℝ) :
    Integrable (fun q : Ioi (0:ℝ) => f q.1) (Measure.volumeIoiPow 3) ↔
      IntegrableOn (fun r : ℝ => r^3*f r) (Ioi 0) := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integrable_withDensity_iff_integrable_smul ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  apply integrable_congr
  refine Filter.Eventually.of_forall ?_
  intro r
  change Real.toNNReal (r.1^3) • f r.1 = r.1^3*f r.1
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.2.out.le _),smul_eq_mul]
  
theorem radial_four_indicator_pow (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (∫ q : Ioi (0:ℝ), (Iio R).indicator (fun x : ℝ => x^k) q.1
      ∂Measure.volumeIoiPow 3) = R^(k+4)/((k:ℝ)+4) := by
  rw [integral_radial_four]
  have he : (∫ r : ℝ in Ioi (0:ℝ), r^3*(Iio R).indicator (fun x : ℝ => x^k) r) =
      ∫ r : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun r => r^(3+k)) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    change r^3*(Iio R).indicator (fun x : ℝ => x^k) r =
      (Iio R).indicator (fun r => r^(3+k)) r
    by_cases h : r ∈ Iio R
    · rw [indicator_of_mem h,indicator_of_mem h,pow_add]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  rw [he,MeasureTheory.integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi,restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hR,integral_pow]
  simp only [show 3+k+1 = k+4 by omega, Nat.cast_add,Nat.cast_ofNat]
  norm_num
  ring

end VarianceDFour
#print axioms VarianceDFour.integrable_polar_volume_iff

open MeasureTheory Set intervalIntegral
namespace VarianceDFour

noncomputable def fifthHeightPrimitive (t : ℝ) : ℝ :=
  -(1-t^2)^(5/2:ℝ)/5+2*(1-t^2)^(7/2:ℝ)/7-(1-t^2)^(9/2:ℝ)/9

theorem fifthHeightPrimitive_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt fifthHeightPrimitive (t^5*heightWeight t) t := by
  have hu : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hd (p : ℝ) (hp : 1 ≤ p) :
      HasDerivAt (fun z : ℝ => (1-z^2)^p) ((-2)*t*p*(1-t^2)^(p-1)) t := by
    have h := (Real.hasDerivAt_rpow_const (x := 1-t^2) (p:=p) (Or.inr hp)).comp t
      ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2))
    have h' : HasDerivAt (fun z : ℝ => (1-z^2)^p)
        (p*(1-t^2)^(p-1)*(0-(2:ℕ)*id t^(2-1)*1)) t := h
    convert h' using 1
    norm_num
    ring
  have h₅ := ((hd (5/2) (by norm_num)).neg).div_const 5
  have h₇ := (((hd (7/2) (by norm_num)).const_mul 2)).div_const 7
  have h₉ := (hd (9/2) (by norm_num)).div_const 9
  have h := (h₅.add h₇).sub h₉
  have he₇ : (1-t^2)^(7/2:ℝ) = (1-t^2)*heightPrimitive t := by
    unfold heightPrimitive
    rw [show (7/2:ℝ)=1+5/2 by norm_num,Real.rpow_add_of_nonneg hu (by norm_num) (by norm_num),Real.rpow_one]
  have heD : t^5*heightWeight t =
      -((-2)*t*(5/2:ℝ)*(1-t^2)^((5/2:ℝ)-1))/5 +
      2*((-2)*t*(7/2:ℝ)*(1-t^2)^((7/2:ℝ)-1))/7 -
      ((-2)*t*(9/2:ℝ)*(1-t^2)^((9/2:ℝ)-1))/9 := by
    rw [show (5/2:ℝ)-1=3/2 by norm_num,show (7/2:ℝ)-1=5/2 by norm_num,
      show (9/2:ℝ)-1=7/2 by norm_num,he₇,
      show (1-t^2)^(5/2:ℝ) = heightPrimitive t from rfl]
    rw [heightPrimitive_eq_mul_weight ⟨by linarith [ht.1],ht.2⟩]
    unfold heightWeight
    ring
  rw [heD]
  exact h

theorem fifth_height_integral :
    (∫ t in (0:ℝ)..1, t^5*heightWeight t) = 8/315 := by
  have hc : Continuous (fun t : ℝ => t^5*heightWeight t) :=
    (continuous_id.pow 5).mul heightWeight_continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    fifthHeightPrimitive_deriv (by rwa [uIcc_of_le zero_le_one] at ht))
      (hc.intervalIntegrable 0 1)]
  norm_num [fifthHeightPrimitive, Real.zero_rpow (show (5/2:ℝ) ≠ 0 by norm_num),
    Real.zero_rpow (show (7/2:ℝ) ≠ 0 by norm_num),Real.zero_rpow (show (9/2:ℝ) ≠ 0 by norm_num)]

theorem height_even_abs_fifth_integral :
    (∫ t in (-1:ℝ)..1, heightWeight t*|t|^5) = 16/315 := by
  let f (t : ℝ) := heightWeight t*|t|^5
  have hf : Continuous f := heightWeight_continuous.mul (continuous_id.abs.pow 5)
  change (∫ t in (-1:ℝ)..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
    (hf.intervalIntegrable 0 1)]
  have h₀ : (∫ t in (-1:ℝ)..0, f t) = ∫ t in (0:ℝ)..1, f t := by
    have h := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=1)
    have h' (t : ℝ) : f (-t) = f t := by simp [f,heightWeight]
    simp_rw [h',neg_zero] at h
    exact h.symm
  have h₁ : (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, t^5*heightWeight t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [f,abs_of_nonneg ht.1,mul_comm]
  rw [h₀,h₁,fifth_height_integral]
  norm_num

theorem normalized_ball_four_height_abs_fifth :
    (∫ x : Space, |x.snd|^5 ∂normalizedBallFour) = 128/(945*Real.pi) := by
  rw [vertical_integral_normalized_ball_four (fun t : ℝ => |t|^5) (by fun_prop)]
  change (8/(3*Real.pi)) * (∫ t in (-1:ℝ)..1, heightWeight t*|t|^5) = _
  rw [height_even_abs_fifth_integral]
  ring

theorem sphere_height_abs_fifth :
    (∫ x : Space, |x.snd|^5 ∂normalizedSphereFour) = 32/(105*Real.pi) := by
  rw [sphere_moment_from_ball _ (by fun_prop) 5, normalized_ball_four_height_abs_fifth]
  · norm_num
    ring
  · intro r hr x
    change |r*x.snd|^5 = _
    rw [abs_mul,abs_of_nonneg hr,mul_pow]

end VarianceDFour
#print axioms VarianceDFour.sphere_height_abs_fifth

open MeasureTheory Set Metric intervalIntegral
open scoped RealInnerProductSpace ENNReal
namespace VarianceDFour

noncomputable def inward (e z : Space) : ℝ := max 0 (-⟪e,z⟫)

theorem endpoint_ray_iff {e θ : Space} (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    e+r • θ ∈ ball 0 1 ↔ r < 2*inward e θ := by
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real,
    norm_smul,he,hθ,Real.norm_eq_abs,abs_of_pos hr,mul_one,real_inner_smul_right]
  unfold inward
  have h : (1:ℝ)^2+2*(r*⟪e,θ⟫)+r^2 < 1^2 ↔ r < -2*⟪e,θ⟫ := by
    constructor <;> intro hh
    · by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hr.le]
    · nlinarith [mul_pos (sub_pos.mpr hh) hr]
  rw [h]
  by_cases h0 : 0 ≤ -⟪e,θ⟫
  · rw [max_eq_right h0]
    ring_nf
  · rw [max_eq_left (le_of_not_ge h0)]
    constructor <;> intro hh <;> exfalso <;> linarith

theorem sphere_integral_from_normalized (f : Space → ℝ) (hf : Continuous f) :
    (∫ θ : sphere (0:Space) 1, f θ.1 ∂(volume : Measure Space).toSphere) =
      2*Real.pi^2 * ∫ x : Space, f x ∂normalizedSphereFour := by
  rw [normalizedSphereFour,integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure,sphere_volume_four]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal (show 0 ≤ 2*Real.pi^2 by positivity),smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem sphere_reflect_integral (f : Space → ℝ) (hf : Continuous f) :
    (∫ x : Space, f (-x) ∂normalizedSphereFour) = ∫ x : Space, f x ∂normalizedSphereFour := by
  let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have h := normalized_sphere_four_invariant L
  change (∫ x : Space, f (L x) ∂normalizedSphereFour) = _
  rw [← integral_map L.continuous.measurable.aemeasurable hf.aestronglyMeasurable, h]

theorem normalized_ball_four_boundary_profile_aux (e : Space) (he : ‖e‖ = 1) :
    (∫ x : Space, ‖e-x‖ ∂normalizedBallFour) =
      (4/5)*(∫ z : Space, (2*inward e z)^5 ∂normalizedSphereFour) := by
  let B := ball (0:Space) 1
  let F := B.indicator (fun x : Space => ‖e-x‖)
  have hI : Integrable F (volume : Measure Space) := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).2
    have hC : Continuous (fun x : Space => ‖e-x‖) := by fun_prop
    exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hI' := hI.comp_add_left e
  have hP := (integrable_polar_volume_iff (fun z : Space => F (e+z))).mp hI'
  rw [normalizedBallFour,MeasureTheory.integral_smul_measure,← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
  change (ENNReal.ofReal (Real.pi^2/2))⁻¹.toReal * (∫ x : Space, F x) = _
  rw [← integral_add_left_eq_self (f := F) e,integral_polar_volume,MeasureTheory.integral_prod _ hP]
  have hEq :
      (∫ θ : sphere (0:Space) 1, ∫ r : Ioi (0:ℝ), F (e+r.1 • θ.1)
        ∂Measure.volumeIoiPow (Module.finrank ℝ Space-1) ∂(volume : Measure Space).toSphere) =
      ∫ θ : sphere (0:Space) 1, (2*inward e θ.1)^5/5 ∂(volume : Measure Space).toSphere := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun θ => ?_
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hfunction : (fun r : Ioi (0:ℝ) => F (e+r.1 • θ.1)) =
        fun r => (Iio (2*inward e θ.1)).indicator (fun s : ℝ => s^1) r.1 := by
      funext r
      have hiff := endpoint_ray_iff he hθ r.2.out
      by_cases h : r.1 ∈ Iio (2*inward e θ.1)
      · unfold F
        rw [indicator_of_mem (hiff.mpr h),indicator_of_mem h,pow_one]
        rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos r.2.out,hθ,mul_one]
      · unfold F
        rw [indicator_of_notMem (mt hiff.mp h),indicator_of_notMem h]
    change (∫ r : Ioi (0:ℝ), F (e+r.1 • θ.1) ∂Measure.volumeIoiPow (Module.finrank ℝ Space-1)) = _
    rw [hfunction,finrank_space]
    norm_num only [Nat.reduceSub]
    rw [radial_four_indicator_pow _ (by unfold inward; positivity) 1]
    norm_num
  rw [hEq,sphere_integral_from_normalized (fun z => (2*inward e z)^5/5) (by unfold inward; fun_prop)]
  rw [MeasureTheory.integral_div]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

theorem normalized_ball_four_boundary_profile :
    (∫ x : Space, ‖axis 1-x‖ ∂normalizedBallFour) = 2048/(525*Real.pi) := by
  let e := axis 1
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have he : ‖e‖ = 1 := by simpa [e] using norm_axis 1
  change (∫ x : Space, ‖e-x‖ ∂normalizedBallFour) = _
  rw [normalized_ball_four_boundary_profile_aux e he]
  let F (z : Space) := (2*inward e z)^5
  have hF : Continuous F := by unfold F inward; fun_prop
  have hI : Integrable F σ := by
    apply (integrable_const (32:ℝ)).mono' hF.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have hh : |⟪e,z⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by rw [he,hz,mul_one])
    have ht := (abs_le.mp hh).1
    have hin : inward e z ≤ 1 := max_le (by norm_num) (by linarith)
    have ho : 0 ≤ 2*inward e z := by unfold inward; positivity
    have hle := pow_le_pow_left₀ ho (show 2*inward e z ≤ 2 by linarith) 5
    rw [show ‖F z‖ = (2*inward e z)^5 from Real.norm_of_nonneg (pow_nonneg ho _)]
    norm_num at hle
    exact hle
  have hI' : Integrable (fun x : Space => F (-x)) σ := by
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hp : Integrable F (σ.map L) := by rw [show σ.map L = σ from normalized_sphere_four_invariant L]; exact hI
    exact (integrable_map_measure hF.aestronglyMeasurable L.continuous.measurable.aemeasurable).mp hp
  have hPair' (x : Space) : F x + F (-x) = 32*|x.snd|^5 := by
    unfold F inward e
    rw [axis_inner,axis_inner]
    simp only [one_mul,WithLp.neg_snd,neg_neg]
    rcases le_total x.snd 0 with hs | hs
    · rw [max_eq_right (neg_nonneg.mpr hs), max_eq_left hs, abs_of_nonpos hs]
      ring
    · rw [max_eq_left (neg_nonpos.mpr hs), max_eq_right hs, abs_of_nonneg hs]
      ring
  have hP : (∫ x : Space, F x + F (-x) ∂σ) = 32*(∫ x : Space, |x.snd|^5 ∂σ) := by
    simp_rw [hPair',MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add hI hI',show (∫ x : Space, F (-x) ∂σ) = ∫ x : Space, F x ∂σ from sphere_reflect_integral F hF,
    show (∫ x : Space, |x.snd|^5 ∂σ) = 32/(105*Real.pi) from sphere_height_abs_fifth] at hP
  change (4/5)*(∫ x : Space, F x ∂σ) = _
  calc
    _ = (2/5)*((∫ x : Space, F x ∂σ)+(∫ x : Space, F x ∂σ)) := by ring
    _ = _ := by rw [hP]; ring

end VarianceDFour
#print axioms VarianceDFour.normalized_ball_four_boundary_profile

end NativeLow
