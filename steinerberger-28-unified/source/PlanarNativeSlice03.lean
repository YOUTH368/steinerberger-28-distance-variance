import PlanarNativeSlice02

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceCut

noncomputable def step (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

noncomputable def cut (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (step t p.1 - step t p.2)^2

theorem cut_indicator (x y : ℝ) (h : x ≤ y) :
    cut (x,y) = (Ico x y).indicator (fun _ => (1:ℝ)) := by
  funext t
  by_cases hx : x ≤ t <;> by_cases hy : y ≤ t
  · simp [cut, step, hx, hy, Set.indicator_of_notMem, mem_Ico, not_lt.mpr hy]
  · simp [cut, step, hx, hy, Set.indicator_of_mem, mem_Ico, lt_of_not_ge hy]
  · exact (hx (h.trans hy)).elim
  · simp [cut, step, hx, hy, Set.indicator_of_notMem, mem_Ico]

theorem cut_swap (x y : ℝ) (t : ℝ) : cut (x,y) t = cut (y,x) t := by
  unfold cut
  ring

theorem cut_integrable_and_integral (x y : ℝ) :
    Integrable (cut (x,y)) ∧ (∫ t, cut (x,y) t) = |x - y| := by
  have aux (u v : ℝ) (h : u ≤ v) :
      Integrable (cut (u,v)) ∧ (∫ t, cut (u,v) t) = v-u := by
    rw [cut_indicator u v h]
    constructor
    · exact (integrable_indicator_iff measurableSet_Ico).2
        (integrableOn_const (measure_Ico_lt_top.ne))
    · rw [integral_indicator measurableSet_Ico, setIntegral_const]
      simp [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  rcases le_total x y with h | h
  · simpa [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using aux x y h
  · rw [show cut (x,y) = cut (y,x) from funext (cut_swap x y),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux y x h

theorem measurable_cut : Measurable (Function.uncurry cut) := by
  change Measurable (fun p : (ℝ × ℝ) × ℝ =>
    ((if p.1.1 ≤ p.2 then (1:ℝ) else 0) - (if p.1.2 ≤ p.2 then 1 else 0))^2)
  exact ((Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst)
    measurable_snd) measurable_const measurable_const).sub
    (Measurable.ite (measurableSet_le (measurable_snd.comp measurable_fst)
    measurable_snd) measurable_const measurable_const)).pow_const 2


variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable def cdfValue (t : ℝ) : ℝ := ∫ x, step t x ∂μ

noncomputable def meanDist : ℝ := ∫ p : ℝ × ℝ, |p.1 - p.2| ∂μ.prod ν

theorem step_integrable (t : ℝ) : Integrable (step t) μ := by
  have he : step t = (Iic t).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [step, Set.indicator, mem_Iic]
  rw [he]
  exact (integrable_const 1).indicator measurableSet_Iic

theorem step_sq (t x : ℝ) : (step t x)^2 = step t x := by
  unfold step
  split <;> norm_num

theorem cut_slice (t : ℝ) :
    (∫ p, cut p t ∂μ.prod ν) = cdfValue μ t + cdfValue ν t -
      2 * cdfValue μ t * cdfValue ν t := by
  have he : (fun p : ℝ × ℝ => cut p t) =
      fun p => step t p.1 + step t p.2 - 2 * (step t p.1 * step t p.2) := by
    funext p
    unfold cut
    nlinarith [step_sq t p.1, step_sq t p.2]
  have hf := step_integrable μ t
  have hg := step_integrable ν t
  have hp : Integrable (fun p : ℝ × ℝ => step t p.1 * step t p.2) (μ.prod ν) :=
    hf.mul_prod hg
  rw [he]
  have hfg : Integrable (fun p : ℝ × ℝ => step t p.1 + step t p.2) (μ.prod ν) :=
    (hf.comp_fst ν).add (hg.comp_snd μ)
  rw [integral_sub hfg (hp.const_mul 2),
    integral_add (show Integrable (fun p : ℝ × ℝ => step t p.1) (μ.prod ν) from hf.comp_fst ν)
      (show Integrable (fun p : ℝ × ℝ => step t p.2) (μ.prod ν) from hg.comp_snd μ),
    integral_const_mul, integral_prod_mul]
  rw [integral_prod _ (hf.comp_fst ν), integral_prod _ (hg.comp_snd μ)]
  simp [cdfValue, mul_assoc]

theorem meanDist_as_cut
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    Integrable (fun t => ∫ p, cut p t ∂μ.prod ν) ∧
      meanDist μ ν = ∫ t, ∫ p, cut p t ∂μ.prod ν := by
  have hi : Integrable (Function.uncurry cut) ((μ.prod ν).prod volume) := by
    apply (integrable_prod_iff measurable_cut.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall (fun p => (cut_integrable_and_integral p.1 p.2).1)
    · have hn : (fun p : ℝ × ℝ => ∫ t, ‖cut p t‖) =
          (fun p : ℝ × ℝ => ‖p.1 - p.2‖) := by
        funext p
        simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (step _ _ - step _ _)), cut]
        exact (cut_integrable_and_integral p.1 p.2).2
      change Integrable (fun p : ℝ × ℝ => ∫ t, ‖cut p t‖) (μ.prod ν)
      rw [hn]
      exact ((hμ.comp_fst ν).sub (hν.comp_snd μ)).norm
  constructor
  · exact hi.integral_prod_right
  · rw [← integral_integral_swap hi]
    unfold meanDist
    congr 1
    funext p
    exact (cut_integrable_and_integral p.1 p.2).2.symm

theorem real_distance_negative_type
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    meanDist μ μ + meanDist ν ν ≤ 2 * meanDist μ ν := by
  obtain ⟨h₁, e₁⟩ := meanDist_as_cut μ μ hμ hμ
  obtain ⟨h₂, e₂⟩ := meanDist_as_cut ν ν hν hν
  obtain ⟨h₃, e₃⟩ := meanDist_as_cut μ ν hμ hν
  rw [e₁,e₂,e₃, ← integral_add h₁ h₂, ← integral_const_mul]
  apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
  intro t
  change (∫ p, cut p t ∂μ.prod μ) + (∫ p, cut p t ∂ν.prod ν) ≤
    2 * ∫ p, cut p t ∂μ.prod ν
  rw [cut_slice μ μ, cut_slice ν ν, cut_slice μ ν]
  nlinarith [sq_nonneg (cdfValue μ t - cdfValue ν t)]


theorem real_distance_identity
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    (Integrable (fun t => (cdfValue μ t - cdfValue ν t)^2)) ∧
    meanDist μ μ + meanDist ν ν - 2 * meanDist μ ν =
      -2 * ∫ t, (cdfValue μ t - cdfValue ν t)^2 := by
  obtain ⟨h₁, e₁⟩ := meanDist_as_cut μ μ hμ hμ
  obtain ⟨h₂, e₂⟩ := meanDist_as_cut ν ν hν hν
  obtain ⟨h₃, e₃⟩ := meanDist_as_cut μ ν hμ hν
  have hsum := (h₁.add h₂).sub (h₃.const_mul 2)
  have he (t : ℝ) :
      (∫ p, cut p t ∂μ.prod μ) + (∫ p, cut p t ∂ν.prod ν) -
        2 * (∫ p, cut p t ∂μ.prod ν) =
        -2 * (cdfValue μ t - cdfValue ν t)^2 := by
    rw [cut_slice μ μ, cut_slice ν ν, cut_slice μ ν]
    ring
  have hE : Integrable (fun t => -2 * (cdfValue μ t - cdfValue ν t)^2) :=
    hsum.congr (Filter.Eventually.of_forall he)
  constructor
  · have h := hE.const_mul (- (1/2 : ℝ))
    convert h using 1
    ext t
    ring
  · rw [e₁, e₂, e₃, ← integral_const_mul, ← integral_add h₁ h₂]
    have hadd : Integrable (fun t => (∫ p, cut p t ∂μ.prod μ) +
          (∫ p, cut p t ∂ν.prod ν)) := h₁.add h₂
    rw [← integral_sub hadd (h₃.const_mul 2), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall he)

section Projection
variable {X : Type*} [MeasurableSpace X]
variable (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def projectedMean (f : X → ℝ) : ℝ :=
  ∫ p : X × X, |f p.1 - f p.2| ∂α.prod β

theorem meanDist_map (f : X → ℝ) (hf : Measurable f) :
    meanDist (α.map f) (β.map f) = projectedMean α β f := by
  unfold meanDist projectedMean
  rw [Measure.map_prod_map α β hf hf]
  exact integral_map (hf.prodMap hf).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun p : ℝ × ℝ => |p.1-p.2|)
      ((α.prod β).map (Prod.map f f)))

theorem projected_negative_type (f : X → ℝ) (hf : Measurable f)
    (ha : Integrable f α) (hb : Integrable f β) :
    projectedMean α α f + projectedMean β β f ≤ 2 * projectedMean α β f := by
  let : IsProbabilityMeasure (α.map f) := α.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure (β.map f) := β.isProbabilityMeasure_map hf.aemeasurable
  have ha' : Integrable (fun x : ℝ => x) (α.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 ha
  have hb' : Integrable (fun x : ℝ => x) (β.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 hb
  simpa only [meanDist_map _ _ f hf] using
    real_distance_negative_type (α.map f) (β.map f) ha' hb'

end Projection


section Plane

open Real

noncomputable def planarProjection (t : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos t + z.im * Real.sin t

theorem planarProjection_repr (t : ℝ) (z : ℂ) :
    planarProjection t z = ‖z‖ * Real.cos (t - z.arg) := by
  rw [planarProjection, Real.cos_sub, mul_add]
  calc
    _ = (‖z‖ * Real.cos z.arg) * Real.cos t + (‖z‖ * Real.sin z.arg) * Real.sin t := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    _ = _ := by ring

theorem planarProjection_le (t : ℝ) (z : ℂ) :
    |planarProjection t z| ≤ ‖z‖ := by
  rw [planarProjection_repr, abs_mul, abs_of_nonneg (norm_nonneg z)]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.abs_cos_le_one _)

theorem planarProjection_sub (t : ℝ) (z w : ℂ) :
    planarProjection t z - planarProjection t w = planarProjection t (z-w) := by
  simp [planarProjection, Complex.sub_re, Complex.sub_im]
  ring

theorem cos_abs_integral :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos t|) = 2 := by
  rw [intervalIntegral.integral_congr (g := Real.cos)]
  · norm_num [integral_cos]
  · intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ht
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ht)

theorem planarProjection_integral (z : ℂ) :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2), |planarProjection t z|) = 2 * ‖z‖ := by
  have hp : Function.Periodic (fun t : ℝ => |Real.cos t|) Real.pi := by
    intro t
    simp [Real.cos_add_pi]
  simp_rw [planarProjection_repr, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => |Real.cos x|)]
  have h := hp.intervalIntegral_add_eq (-(Real.pi/2)-z.arg) (-(Real.pi/2))
  rw [show -(Real.pi/2)-z.arg+Real.pi = Real.pi/2-z.arg by ring,
    show -(Real.pi/2)+Real.pi = Real.pi/2 by ring, cos_abs_integral] at h
  rw [h, mul_comm]


noncomputable def angleMeasure : Measure ℝ :=
  volume.restrict (Ioc (-(Real.pi/2)) (Real.pi/2))

instance : IsFiniteMeasure angleMeasure := ⟨by
  unfold angleMeasure
  rw [Measure.restrict_apply_univ]
  exact measure_Ioc_lt_top⟩

variable (α β : Measure ℂ) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def planarMean : ℝ :=
  ∫ p : ℂ × ℂ, ‖p.1 - p.2‖ ∂α.prod β

theorem planarMean_projection
    (ha : Integrable (fun z : ℂ => ‖z‖) α)
    (hb : Integrable (fun z : ℂ => ‖z‖) β) :
    Integrable (fun t => projectedMean α β (planarProjection t)) angleMeasure ∧
      2 * planarMean α β = ∫ t, projectedMean α β (planarProjection t) ∂angleMeasure := by
  have hmeas : Measurable (Function.uncurry (fun (p : ℂ × ℂ) (t : ℝ) =>
        |planarProjection t (p.1 - p.2)|)) := by
    unfold Function.uncurry planarProjection
    fun_prop
  have hh : Integrable (Function.uncurry (fun (p : ℂ × ℂ) (t : ℝ) =>
        |planarProjection t (p.1 - p.2)|)) ((α.prod β).prod angleMeasure) := by
    have hs := ((ha.comp_fst β).add (hb.comp_snd α)).comp_fst angleMeasure
    apply hs.mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖|planarProjection p.2 (p.1.1 - p.1.2)|‖ ≤ ‖p.1.1‖ + ‖p.1.2‖
      rw [Real.norm_eq_abs, abs_abs]
      exact (planarProjection_le _ _).trans (norm_sub_le _ _)
  have hi (z : ℂ) : (∫ t, |planarProjection t z| ∂angleMeasure) = 2 * ‖z‖ := by
    unfold angleMeasure
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact planarProjection_integral z
  have hread (t : ℝ) :
      (∫ p : ℂ × ℂ, |planarProjection t (p.1 - p.2)| ∂α.prod β) =
        projectedMean α β (planarProjection t) := by
    unfold projectedMean
    simp_rw [planarProjection_sub]
  constructor
  · exact hh.integral_prod_right.congr (Filter.Eventually.of_forall hread)
  · calc
      _ = ∫ p : ℂ × ℂ, 2 * ‖p.1 - p.2‖ ∂α.prod β := (integral_const_mul _ _).symm
      _ = ∫ p : ℂ × ℂ, ∫ t, |planarProjection t (p.1 - p.2)| ∂angleMeasure ∂α.prod β :=
        integral_congr_ae (Filter.Eventually.of_forall (fun p => (hi _).symm))
      _ = ∫ t, ∫ p : ℂ × ℂ, |planarProjection t (p.1 - p.2)| ∂α.prod β ∂angleMeasure :=
        integral_integral_swap hh
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hread)

theorem complex_distance_negative_type
    (ha : Integrable (fun z : ℂ => ‖z‖) α)
    (hb : Integrable (fun z : ℂ => ‖z‖) β) :
    planarMean α α + planarMean β β ≤ 2 * planarMean α β := by
  obtain ⟨h₁,e₁⟩ := planarMean_projection α α ha ha
  obtain ⟨h₂,e₂⟩ := planarMean_projection β β hb hb
  obtain ⟨h₃,e₃⟩ := planarMean_projection α β ha hb
  have hle : (∫ t, projectedMean α α (planarProjection t) ∂angleMeasure) +
      (∫ t, projectedMean β β (planarProjection t) ∂angleMeasure) ≤
      2 * (∫ t, projectedMean α β (planarProjection t) ∂angleMeasure) := by
    rw [← integral_add h₁ h₂, ← integral_const_mul]
    apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
    intro t
    have hmeas : Measurable (planarProjection t) := by
      unfold planarProjection
      fun_prop
    have hp : ∀ (γ : Measure ℂ), Integrable (fun z : ℂ => ‖z‖) γ →
        Integrable (planarProjection t) γ := fun γ hγ =>
      hγ.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (by
        intro z
        rw [Real.norm_eq_abs]
        exact planarProjection_le t z))
    exact projected_negative_type α β (planarProjection t) hmeas (hp α ha) (hp β hb)
  rw [← e₁, ← e₂, ← e₃] at hle
  linarith

end Plane

section Euclidean

open ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable def gaussianAbsMean : ℝ :=
  ∫ a : ℝ, |a| ∂(gaussianReal 0 1)

theorem gaussianAbsMean_pos : 0 < gaussianAbsMean := by
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using (IsGaussian.integrable_id
      (μ := gaussianReal 0 1)).norm
  have hn : 0 ≤ gaussianAbsMean := integral_nonneg (fun x => abs_nonneg x)
  by_contra! h
  have hz : gaussianAbsMean = 0 := h.antisymm hn
  have he : (fun x : ℝ => |x|) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).1 hz
  have hm : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : NNReal) ≠ 0) (by simp)
  have hne : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0 := by
    rwa [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {0} by ext; simp]
  have : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), False := by
    filter_upwards [he, hne] with x hx hnx
    exact hnx (abs_eq_zero.mp hx)
  have hzμ : gaussianReal 0 1 = 0 := by simpa using this
  exact IsProbabilityMeasure.ne_zero _ hzμ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_gaussian_integral (x : E) :
    (∫ z : E, |⟪z,x⟫| ∂(stdGaussian E)) = gaussianAbsMean * ‖x‖ := by
  let L := innerSL ℝ x
  have hm : (stdGaussian E).map L =
      (gaussianReal 0 1).map (fun a : ℝ => ‖x‖ * a) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp [L, innerSL_apply_norm, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  calc
    _ = ∫ z : E, |L z| ∂(stdGaussian E) := by
      simp_rw [L, innerSL_apply_apply, real_inner_comm]
    _ = ∫ a : ℝ, |a| ∂((stdGaussian E).map L) := by
      rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    _ = ∫ a : ℝ, |‖x‖ * a| ∂(gaussianReal 0 1) := by
      rw [hm, integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
      simp_rw [abs_mul, abs_of_nonneg (norm_nonneg x), integral_const_mul]
      exact mul_comm ‖x‖ gaussianAbsMean

variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def innerSpaceMean : ℝ :=
  ∫ p : E × E, ‖p.1 - p.2‖ ∂α.prod β

theorem innerSpace_projection
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    Integrable (fun t => projectedMean α β (fun x => ⟪t,x⟫)) (stdGaussian E) ∧
      gaussianAbsMean * innerSpaceMean α β =
        ∫ t, projectedMean α β (fun x => ⟪t,x⟫) ∂(stdGaussian E) := by
  let k (p : E × E) (z : E) := |⟪z,p.1-p.2⟫|
  have hmeas : Measurable (Function.uncurry k) := by
    unfold Function.uncurry k
    fun_prop
  have hg : Integrable (fun z : E => ‖z‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  have hs : Integrable (fun p : E × E => ‖p.1‖ + ‖p.2‖) (α.prod β) :=
    (ha.comp_fst β).add (hb.comp_snd α)
  have hh : Integrable (Function.uncurry k) ((α.prod β).prod (stdGaussian E)) := by
    apply (hs.mul_prod hg).mono' hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      change ‖|⟪p.2,p.1.1 - p.1.2⟫|‖ ≤ (‖p.1.1‖ + ‖p.1.2‖) * ‖p.2‖
      rw [Real.norm_eq_abs, abs_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
  have hread (t : E) :
      (∫ p : E × E, k p t ∂α.prod β) =
        projectedMean α β (fun x => ⟪t,x⟫) := by
    unfold projectedMean k
    simp_rw [inner_sub_right]
  constructor
  · exact hh.integral_prod_right.congr (Filter.Eventually.of_forall hread)
  · calc
      _ = ∫ p : E × E, gaussianAbsMean * ‖p.1 - p.2‖ ∂α.prod β :=
        (integral_const_mul _ _).symm
      _ = ∫ p : E × E, ∫ t, k p t ∂(stdGaussian E) ∂α.prod β :=
        integral_congr_ae (Filter.Eventually.of_forall (fun p => (inner_gaussian_integral _).symm))
      _ = ∫ t, ∫ p : E × E, k p t ∂α.prod β ∂(stdGaussian E) :=
        integral_integral_swap hh
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hread)

theorem inner_space_distance_negative_type
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α + innerSpaceMean β β ≤ 2 * innerSpaceMean α β := by
  obtain ⟨h₁,e₁⟩ := innerSpace_projection α α ha ha
  obtain ⟨h₂,e₂⟩ := innerSpace_projection β β hb hb
  obtain ⟨h₃,e₃⟩ := innerSpace_projection α β ha hb
  have hle : (∫ t, projectedMean α α (fun x => ⟪t,x⟫) ∂(stdGaussian E)) +
      (∫ t, projectedMean β β (fun x => ⟪t,x⟫) ∂(stdGaussian E)) ≤
      2 * (∫ t, projectedMean α β (fun x => ⟪t,x⟫) ∂(stdGaussian E)) := by
    rw [← integral_add h₁ h₂, ← integral_const_mul]
    apply integral_mono (h₁.add h₂) (h₃.const_mul 2)
    intro t
    have hm : Measurable (fun x : E => ⟪t,x⟫) := by fun_prop
    have hp : ∀ (γ : Measure E), Integrable (fun z : E => ‖z‖) γ →
        Integrable (fun x : E => ⟪t,x⟫) γ := fun γ hγ =>
      (hγ.const_mul ‖t‖).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (by
        intro z
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _))
    exact projected_negative_type α β _ hm (hp α ha) (hp β hb)
  rw [← e₁, ← e₂, ← e₃] at hle
  exact le_of_mul_le_mul_left (by linarith : gaussianAbsMean *
    (innerSpaceMean α α + innerSpaceMean β β) ≤ gaussianAbsMean *
      (2 * innerSpaceMean α β)) gaussianAbsMean_pos

end Euclidean


section StrictReal
open ProbabilityTheory

theorem cdfValue_eq_cdf (t : ℝ) : cdfValue μ t = cdf μ t := by
  have he : step t = (Iic t).indicator (fun _ => (1:ℝ)) := by
    funext x
    simp [step, Set.indicator, mem_Iic]
  rw [cdfValue, he, integral_indicator measurableSet_Iic, setIntegral_const, cdf_eq_real]
  simp

theorem real_distance_eq_iff
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    meanDist μ μ + meanDist ν ν = 2 * meanDist μ ν ↔ μ = ν := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨hi, he⟩ := real_distance_identity μ ν hμ hν
    have hz : (∫ t, (cdfValue μ t - cdfValue ν t)^2) = 0 := by linarith
    have hae : (fun t => (cdfValue μ t - cdfValue ν t)^2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 hz
    have hd : Dense {t | cdf μ t = cdf ν t} := Measure.dense_of_ae (μ := volume) (by
      filter_upwards [hae] with t ht
      change (cdfValue μ t - cdfValue ν t)^2 = 0 at ht
      rw [cdfValue_eq_cdf μ, cdfValue_eq_cdf ν] at ht
      nlinarith)
    have hfun : cdf μ = cdf ν := by
      ext t
      let S := {x | cdf μ x = cdf ν x} ∩ Ici t
      have hcl : t ∈ closure S := by
        refine Metric.mem_closure_iff.mpr fun ε hε => ?_
        obtain ⟨y, hy, hye⟩ := hd.exists_mem_open (U := Ioo t (t+ε))
          isOpen_Ioo (nonempty_Ioo.mpr (by linarith))
        refine ⟨y, ⟨hy, hye.1.le⟩, ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hye.1.le)]
        linarith [hye.2]
      have hct : ContinuousWithinAt (fun x => cdf μ x - cdf ν x) S t :=
        (((cdf μ).right_continuous t).sub ((cdf ν).right_continuous t)).mono inter_subset_right
      have hzero := hct.mem_closure hcl (t := ({0} : Set ℝ)) (fun x hx => by
        exact Set.mem_singleton_iff.mpr (sub_eq_zero.mpr hx.1))
      simpa [sub_eq_zero] using hzero
    rw [← measure_cdf μ, ← measure_cdf ν, hfun]
  · rintro rfl
    ring

end StrictReal


section StrictEuclidean

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem standardGaussian_openPositive : (stdGaussian E).IsOpenPosMeasure := by
  let G := gaussianReal 0 1
  let _ : G.IsOpenPosMeasure := by
    constructor
    intro U hU hne h0
    exact hU.measure_ne_zero volume hne
      (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h0)
  let b := stdOrthonormalBasis ℝ E
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  apply Continuous.isOpenPosMeasure_map (μ := Measure.pi (fun _ : Fin (Module.finrank ℝ E) => G))
  · fun_prop
  · intro x
    exact ⟨fun i => b.repr x i, b.sum_repr x⟩

variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem projected_eq_imp_map_eq (f : E → ℝ) (hf : Measurable f)
    (ha : Integrable f α) (hb : Integrable f β)
    (he : projectedMean α α f + projectedMean β β f = 2 * projectedMean α β f) :
    α.map f = β.map f := by
  let : IsProbabilityMeasure (α.map f) := α.isProbabilityMeasure_map hf.aemeasurable
  let : IsProbabilityMeasure (β.map f) := β.isProbabilityMeasure_map hf.aemeasurable
  have ha' : Integrable (fun x : ℝ => x) (α.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 ha
  have hb' : Integrable (fun x : ℝ => x) (β.map f) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hf.aemeasurable).2 hb
  apply (real_distance_eq_iff (α.map f) (β.map f) ha' hb').1
  simpa only [meanDist_map _ _ f hf] using he

theorem charFun_inner_map (γ : Measure E) (t : E) :
    charFun (γ.map (fun x => ⟪t,x⟫)) 1 = charFun γ t := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [real_inner_comm t x]

theorem inner_space_distance_eq_iff
    (ha : Integrable (fun z : E => ‖z‖) α)
    (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α + innerSpaceMean β β = 2 * innerSpaceMean α β ↔ α = β := by
  refine ⟨?_, ?_⟩
  · intro he
    let f (t : E) (x : E) := ⟪t,x⟫
    let g (t : E) := 2 * projectedMean α β (f t) -
      (projectedMean α α (f t) + projectedMean β β (f t))
    obtain ⟨h₁,e₁⟩ := innerSpace_projection α α ha ha
    obtain ⟨h₂,e₂⟩ := innerSpace_projection β β hb hb
    obtain ⟨h₃,e₃⟩ := innerSpace_projection α β ha hb
    have h12 : Integrable (fun t => projectedMean α α (f t) + projectedMean β β (f t))
        (stdGaussian E) := h₁.add h₂
    have hi : Integrable g (stdGaussian E) := (h₃.const_mul 2).sub h12
    have hm (t : E) : Measurable (f t) := by unfold f; fun_prop
    have hp (t : E) (γ : Measure E) (hγ : Integrable (fun z : E => ‖z‖) γ) :
        Integrable (f t) γ := (hγ.const_mul ‖t‖).mono' (hm t).aestronglyMeasurable
          (Filter.Eventually.of_forall (by
            intro z
            change ‖⟪t,z⟫‖ ≤ _
            rw [Real.norm_eq_abs]
            exact abs_real_inner_le_norm _ _))
    have hn (t : E) : 0 ≤ g t :=
      sub_nonneg.mpr (projected_negative_type α β (f t) (hm t) (hp t α ha) (hp t β hb))
    have hz : ∫ t, g t ∂(stdGaussian E) = 0 := by
      unfold g
      rw [integral_sub (h₃.const_mul 2) h12, integral_add h₁ h₂, integral_const_mul,
        ← e₁, ← e₂, ← e₃]
      linarith [congrArg (gaussianAbsMean * ·) he]
    have heq := (integral_eq_zero_iff_of_nonneg hn hi).1 hz
    have hae : charFun α =ᵐ[stdGaussian E] charFun β := by
      filter_upwards [heq] with t ht
      have hmap := projected_eq_imp_map_eq α β (f t) (hm t) (hp t α ha) (hp t β hb)
        (by
          change 2 * projectedMean α β (f t) -
            (projectedMean α α (f t) + projectedMean β β (f t)) = 0 at ht
          linarith)
      have hc := congrArg (fun γ => charFun γ (1 : ℝ)) hmap
      simpa only [f, charFun_inner_map] using hc
    let _ : (stdGaussian E).IsOpenPosMeasure := standardGaussian_openPositive
    exact Measure.ext_of_charFun
      (Measure.eq_of_ae_eq hae continuous_charFun continuous_charFun)
  · rintro rfl
    ring

end StrictEuclidean


section Deficit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

noncomputable def distancePotential (β : Measure E) (x : E) : ℝ :=
  ∫ y, ‖x - y‖ ∂β

theorem potential_integral
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    (∫ x, distancePotential β x ∂α) = innerSpaceMean α β := by
  have hInt : Integrable (fun p : E × E => ‖p.1 - p.2‖) (α.prod β) :=
    ((ha.comp_fst β).add (hb.comp_snd α)).mono'
      (by fun_prop) (Filter.Eventually.of_forall (by
        intro p
        change ‖‖p.1 - p.2‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _))
  exact integral_integral hInt

theorem distance_mean_deficit
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean α α - innerSpaceMean β β ≤
      2 * ((∫ x, distancePotential β x ∂α) - (∫ x, distancePotential β x ∂β)) := by
  rw [potential_integral α β ha hb, potential_integral β β hb hb]
  linarith [inner_space_distance_negative_type α β ha hb]

theorem distance_mean_deficit_strict
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (hne : α ≠ β) :
    innerSpaceMean α α - innerSpaceMean β β <
      2 * ((∫ x, distancePotential β x ∂α) - (∫ x, distancePotential β x ∂β)) := by
  rw [potential_integral α β ha hb, potential_integral β β hb hb]
  have hs := lt_of_le_of_ne (inner_space_distance_negative_type α β ha hb)
    (fun h => hne ((inner_space_distance_eq_iff α β ha hb).1 h))
  linarith

end Deficit


section Midpoint

variable {X : Type*} [MeasurableSpace X]

noncomputable def midpointLaw (α β : Measure X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • (α + β)

instance midpointLaw_isProbability (α β : Measure X)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    IsProbabilityMeasure (midpointLaw α β) := ⟨by
  simp [midpointLaw]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

theorem integrable_midpointLaw {Y : Type*} [NormedAddCommGroup Y] {f : X → Y}
    {α β : Measure X} (ha : Integrable f α) (hb : Integrable f β) :
    Integrable f (midpointLaw α β) :=
  (ha.add_measure hb).smul_measure (by norm_num)

theorem integral_midpointLaw {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {α β : Measure X} (ha : Integrable f α) (hb : Integrable f β) :
    (∫ x, f x ∂(midpointLaw α β)) = (2 : ℝ)⁻¹ • ((∫ x, f x ∂α) + (∫ x, f x ∂β)) := by
  rw [midpointLaw, integral_smul_measure, integral_add_measure ha hb]
  norm_num

end Midpoint

section MidpointEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]

theorem integrable_potential_slice (x : E) (ha : Integrable (fun z : E => ‖z‖) α) :
    Integrable (fun y => ‖x-y‖) α := by
  apply ((integrable_const ‖x‖).add ha).mono' (by fun_prop)
  exact Filter.Eventually.of_forall fun y => by
    change ‖‖x-y‖‖ ≤ ‖x‖ + ‖y‖
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _

theorem integrable_distancePotential
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    Integrable (distancePotential β) α := by
  have hInt : Integrable (fun p : E × E => ‖p.1 - p.2‖) (α.prod β) :=
    ((ha.comp_fst β).add (hb.comp_snd α)).mono'
      (by fun_prop) (Filter.Eventually.of_forall (by
        intro p
        change ‖‖p.1 - p.2‖‖ ≤ _
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _))
  exact hInt.integral_prod_left

omit [BorelSpace E] in
theorem innerSpaceMean_symm : innerSpaceMean α β = innerSpaceMean β α := by
  unfold innerSpaceMean
  rw [← integral_prod_swap]
  simp [norm_sub_rev]

theorem midpoint_mean_formula
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean (midpointLaw α β) (midpointLaw α β) =
      (innerSpaceMean α α + 2 * innerSpaceMean α β + innerSpaceMean β β)/4 := by
  let m := midpointLaw α β
  have hm : Integrable (fun z : E => ‖z‖) m := integrable_midpointLaw ha hb
  change innerSpaceMean m m = _
  rw [← potential_integral m m hm hm]
  have hP (x : E) :
      distancePotential m x = (2 : ℝ)⁻¹ * (distancePotential α x + distancePotential β x) := by
    exact integral_midpointLaw (integrable_potential_slice α x ha)
      (integrable_potential_slice β x hb)
  simp_rw [hP]
  rw [integral_const_mul, integral_add (integrable_distancePotential m α hm ha)
    (integrable_distancePotential m β hm hb)]
  rw [show (∫ x, distancePotential α x ∂m) = (2 : ℝ)⁻¹ *
      ((∫ x, distancePotential α x ∂α) + (∫ x, distancePotential α x ∂β)) from
      integral_midpointLaw (integrable_distancePotential α α ha ha)
        (integrable_distancePotential β α hb ha),
    show (∫ x, distancePotential β x ∂m) = (2 : ℝ)⁻¹ *
      ((∫ x, distancePotential β x ∂α) + (∫ x, distancePotential β x ∂β)) from
      integral_midpointLaw (integrable_distancePotential α β ha hb)
        (integrable_distancePotential β β hb hb)]
  rw [potential_integral α α ha ha, potential_integral β α hb ha,
    potential_integral α β ha hb, potential_integral β β hb hb,
    innerSpaceMean_symm β α]
  ring

theorem strict_midpoint_mean
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (hne : α ≠ β) :
    (innerSpaceMean α α + innerSpaceMean β β) / 2 <
      innerSpaceMean (midpointLaw α β) (midpointLaw α β) := by
  rw [midpoint_mean_formula α β ha hb]
  have hs := lt_of_le_of_ne (inner_space_distance_negative_type α β ha hb)
    (fun h => hne ((inner_space_distance_eq_iff α β ha hb).1 h))
  linarith

end MidpointEuclidean


section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def centeredVarianceObj (μ : Measure E) : ℝ :=
  2 * (∫ z, ‖z‖^2 ∂μ) - (innerSpaceMean μ μ)^2

theorem strict_midpoint_centered_objective (α β : Measure E)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β)
    (ha₂ : Integrable (fun z : E => ‖z‖^2) α) (hb₂ : Integrable (fun z : E => ‖z‖^2) β)
    (he₁ : innerSpaceMean α α = innerSpaceMean β β)
    (he₂ : (∫ z, ‖z‖^2 ∂α) = (∫ z, ‖z‖^2 ∂β))
    (hne : α ≠ β) :
    centeredVarianceObj (midpointLaw α β) < centeredVarianceObj α := by
  have h := strict_midpoint_mean α β ha hb hne
  have hm : 0 ≤ innerSpaceMean α α := integral_nonneg (fun _ => norm_nonneg _)
  have hM : innerSpaceMean α α < innerSpaceMean (midpointLaw α β) (midpointLaw α β) := by
    linarith
  have hsq := sq_lt_sq' (by linarith : -innerSpaceMean
    (midpointLaw α β) (midpointLaw α β) < innerSpaceMean α α) hM
  unfold centeredVarianceObj
  rw [integral_midpointLaw ha₂ hb₂, ← he₂]
  change 2 * ((2 : ℝ)⁻¹ * _) - _ < _
  norm_num
  linarith

theorem innerSpaceMean_isometry_map (μ : Measure E) [IsProbabilityMeasure μ]
    (f : E → E) (hf : Isometry f) :
    innerSpaceMean (μ.map f) (μ.map f) = innerSpaceMean μ μ := by
  have hm := hf.continuous.measurable
  unfold innerSpaceMean
  rw [Measure.map_prod_map μ μ hm hm, integral_map (hm.prodMap hm).aemeasurable (by fun_prop)]
  exact integral_congr_ae (Filter.Eventually.of_forall (by
    intro p
    change ‖f p.1 - f p.2‖ = ‖p.1 - p.2‖
    simpa only [dist_eq_norm] using hf.dist_eq p.1 p.2))

theorem rotation_midpoint_improves (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (f : E → E) (hf : Isometry f) (h0 : f 0 = 0)
    (hne : μ.map f ≠ μ) :
    centeredVarianceObj (midpointLaw μ (μ.map f)) < centeredVarianceObj μ := by
  have hm := hf.continuous.measurable
  let : IsProbabilityMeasure (μ.map f) := μ.isProbabilityMeasure_map hm.aemeasurable
  have hnorm (x : E) : ‖f x‖ = ‖x‖ := by
    simpa only [h0, dist_zero_right] using hf.dist_eq x 0
  have hf₁ : Integrable (fun z : E => ‖z‖) (μ.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖f z‖) μ
    simp_rw [hnorm]
    exact h₁
  have hf₂ : Integrable (fun z : E => ‖z‖^2) (μ.map f) := by
    apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖f z‖^2) μ
    simp_rw [hnorm]
    exact h₂
  refine strict_midpoint_centered_objective μ (μ.map f) h₁ hf₁ h₂ hf₂
    (innerSpaceMean_isometry_map μ f hf).symm ?_ hne.symm
  rw [integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [hnorm]

/-- Any minimizer of the centered moment objective is invariant under a fixed
origin-preserving isometry, provided the admissible class contains its midpoint
with the image law. No Haar measure is needed. -/
theorem minimizer_invariant_of_midpoint (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (admissible : Measure E → Prop)
    (hmin : ∀ ν, admissible ν → centeredVarianceObj μ ≤ centeredVarianceObj ν)
    (f : E → E) (hf : Isometry f) (h0 : f 0 = 0)
    (hmid : admissible (midpointLaw μ (μ.map f))) :
    μ.map f = μ := by
  by_contra h
  exact (not_lt_of_ge (hmin _ hmid)) (rotation_midpoint_improves μ h₁ h₂ f hf h0 h)


open scoped RealInnerProductSpace in
theorem centered_pair_square (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (hc : (∫ z : E, z ∂μ) = 0) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) = 2 * (∫ z, ‖z‖^2 ∂μ) := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => ⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  have hz : (∫ p : E × E, ⟪p.1,p.2⟫ ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, ⟪x,y⟫ ∂μ) = 0 := by
      simpa [innerSL_apply_apply, hc] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he, integral_zero]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*⟪p.1,p.2⟫) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp
  ring

theorem centered_objective_eq_pair_variance (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ)
    (h₂ : Integrable (fun z : E => ‖z‖^2) μ)
    (hc : (∫ z : E, z ∂μ) = 0) :
    centeredVarianceObj μ =
      (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) - (innerSpaceMean μ μ)^2 := by
  rw [centeredVarianceObj, centered_pair_square μ h₁ h₂ hc]

end Rotation


section Capped

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure CenteredCappedLaw (c : ℝ≥0∞) (μ : Measure E) : Prop where
  probability : IsProbabilityMeasure μ
  cap : μ ≤ c • (volume : Measure E)
  h₂ : Integrable (fun z : E => ‖z‖^2) μ
  centered : (∫ z : E, z ∂μ) = 0

theorem CenteredCappedLaw.firstMoment {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) : Integrable (fun z : E => ‖z‖) μ := by
  let := h.probability
  apply ((integrable_const (1:ℝ)).add h.h₂).mono' (by fun_prop)
  exact Filter.Eventually.of_forall (by
    intro z
    change ‖‖z‖‖ ≤ 1 + ‖z‖^2
    rw [Real.norm_of_nonneg (norm_nonneg z)]
    nlinarith [sq_nonneg (‖z‖ - 1/2)])

theorem CenteredCappedLaw.midpoint {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β) :
    CenteredCappedLaw c (midpointLaw α β) := by
  let := ha.probability
  let := hb.probability
  refine ⟨inferInstance, ?_, integrable_midpointLaw ha.h₂ hb.h₂, ?_⟩
  · apply Measure.le_iff.2
    intro s hs
    simp only [midpointLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((c * volume s) + (c * volume s)) := by
        gcongr
        · exact Measure.le_iff.1 ha.cap s hs
        · exact Measure.le_iff.1 hb.cap s hs
      _ = _ := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  · have ha' : Integrable (fun z : E => z) α :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ha.firstMoment
    have hb' : Integrable (fun z : E => z) β :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 hb.firstMoment
    rw [integral_midpointLaw ha' hb', ha.centered, hb.centered, add_zero, smul_zero]

theorem CenteredCappedLaw.rotate {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) (L : E ≃ₗᵢ[ℝ] E) :
    CenteredCappedLaw c (μ.map L) := by
  let := h.probability
  have hm := L.continuous.measurable
  refine ⟨μ.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_, ?_⟩
  · calc
      _ ≤ (c • (volume : Measure E)).map L := Measure.map_mono h.cap hm
      _ = _ := by rw [Measure.map_smul, L.measurePreserving.map_eq]
  · apply (integrable_map_measure (by fun_prop) hm.aemeasurable).2
    change Integrable (fun z => ‖L z‖^2) μ
    simpa only [LinearIsometryEquiv.norm_map] using h.h₂
  · rw [integral_map hm.aemeasurable (by fun_prop)]
    exact (L.toLinearIsometry.integral_comp_comm (fun z : E => z)).trans (by
      rw [h.centered]
      exact map_zero L)

noncomputable def pairDistanceVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) - (innerSpaceMean μ μ)^2

theorem CenteredCappedLaw.objective_eq {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) : centeredVarianceObj μ = pairDistanceVariance μ := by
  let := h.probability
  exact centered_objective_eq_pair_variance μ h.firstMoment h.h₂ h.centered

/-- A minimizer of pair-distance variance among centered Borel probability laws
bounded by a fixed multiple of volume is invariant under every orthogonal
linear transformation. Minimizer existence is not assumed or proved here. -/
theorem pair_variance_minimizer_rotation_invariant {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (L : E ≃ₗᵢ[ℝ] E) :
    μ.map L = μ := by
  let := h.probability
  apply minimizer_invariant_of_midpoint μ h.firstMoment h.h₂
    (CenteredCappedLaw c) (f := (L : E → E)) (hf := L.isometry) (h0 := map_zero L)
  · intro ν hν
    rw [h.objective_eq, hν.objective_eq]
    exact hmin ν hν
  · exact h.midpoint (h.rotate L)

end Capped


section Blend

variable {X : Type*} [MeasurableSpace X]

noncomputable def blendLaw (t : ℝ) (α β : Measure X) : Measure X :=
  ENNReal.ofReal (1-t) • α + ENNReal.ofReal t • β

theorem blendLaw_probability (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (blendLaw t α β) := ⟨by
  simp [blendLaw]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht') ht]
  simp⟩

theorem integrable_blendLaw {Y : Type*} [NormedAddCommGroup Y] {f : X → Y}
    {α β : Measure X} (t : ℝ) (ha : Integrable f α) (hb : Integrable f β) :
    Integrable f (blendLaw t α β) :=
  (ha.smul_measure ENNReal.ofReal_ne_top).add_measure (hb.smul_measure ENNReal.ofReal_ne_top)

theorem integral_blendLaw {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}
    {α β : Measure X} (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : Integrable f α) (hb : Integrable f β) :
    (∫ x, f x ∂(blendLaw t α β)) =
      (1-t) • (∫ x, f x ∂α) + t • (∫ x, f x ∂β) := by
  rw [blendLaw, integral_add_measure (ha.smul_measure ENNReal.ofReal_ne_top)
    (hb.smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht')]

end Blend

section FirstVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem CenteredCappedLaw.blend {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    CenteredCappedLaw c (blendLaw t α β) := by
  let := ha.probability
  let := hb.probability
  refine ⟨blendLaw_probability α β t ht ht', ?_, integrable_blendLaw t ha.h₂ hb.h₂, ?_⟩
  · apply Measure.le_iff.2
    intro s hs
    simp only [blendLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (1-t) * (c * volume s) + ENNReal.ofReal t * (c * volume s) := by
        gcongr
        · exact Measure.le_iff.1 ha.cap s hs
        · exact Measure.le_iff.1 hb.cap s hs
      _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht') ht]
        simp
  · have ha' : Integrable (fun z : E => z) α :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 ha.firstMoment
    have hb' : Integrable (fun z : E => z) β :=
      (integrable_norm_iff continuous_id.aestronglyMeasurable).1 hb.firstMoment
    rw [integral_blendLaw t ht ht' ha' hb', ha.centered, hb.centered]
    simp

theorem blend_mean_formula (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : Integrable (fun z : E => ‖z‖) α) (hb : Integrable (fun z : E => ‖z‖) β) :
    innerSpaceMean (blendLaw t α β) (blendLaw t α β) =
      (1-t)^2 * innerSpaceMean α α + 2*t*(1-t)*innerSpaceMean α β +
        t^2 * innerSpaceMean β β := by
  let m := blendLaw t α β
  let : IsProbabilityMeasure m := blendLaw_probability α β t ht ht'
  have hm : Integrable (fun z : E => ‖z‖) m := integrable_blendLaw t ha hb
  change innerSpaceMean m m = _
  rw [← potential_integral m m hm hm]
  have hP (x : E) :
      distancePotential m x = (1-t)*distancePotential α x + t*distancePotential β x :=
    integral_blendLaw t ht ht' (integrable_potential_slice α x ha)
      (integrable_potential_slice β x hb)
  simp_rw [hP]
  rw [integral_add ((integrable_distancePotential m α hm ha).const_mul (1-t))
    ((integrable_distancePotential m β hm hb).const_mul t), integral_const_mul, integral_const_mul]
  rw [show (∫ x, distancePotential α x ∂m) = (1-t) *
      (∫ x, distancePotential α x ∂α) + t * (∫ x, distancePotential α x ∂β) from
      integral_blendLaw t ht ht' (integrable_distancePotential α α ha ha)
        (integrable_distancePotential β α hb ha),
    show (∫ x, distancePotential β x ∂m) = (1-t) *
      (∫ x, distancePotential β x ∂α) + t * (∫ x, distancePotential β x ∂β) from
      integral_blendLaw t ht ht' (integrable_distancePotential α β ha hb)
        (integrable_distancePotential β β hb hb)]
  rw [potential_integral α α ha ha, potential_integral β α hb ha,
    potential_integral α β ha hb, potential_integral β β hb hb,
    innerSpaceMean_symm β α]
  ring


/-- First-order optimality among all centered laws with the same density cap:
the minimizer minimizes the integrated potential-adjusted squared radius. -/
theorem pair_variance_minimizer_first_variation {c : ℝ≥0∞} {α β : Measure E}
    (ha : CenteredCappedLaw c α) (hb : CenteredCappedLaw c β)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance α ≤ pairDistanceVariance ν) :
    (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂α) ≤
      (∫ x, (‖x‖^2 - 2 * innerSpaceMean α α * distancePotential α x) ∂β) := by
  let := ha.probability
  let := hb.probability
  let A := ∫ z, ‖z‖^2 ∂α
  let B := ∫ z, ‖z‖^2 ∂β
  let M := innerSpaceMean α α
  let K := innerSpaceMean α β
  let N := innerSpaceMean β β
  let d := 2*(K-M)
  let e := M-2*K+N
  let g (t : ℝ) := 2*(B-A)-2*M*d - (d^2+2*M*e)*t - 2*d*e*t^2 - e^2*t^3
  have hge (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : 0 ≤ g t := by
    have hC := ha.blend hb t ht.le ht'
    have hle := hmin _ hC
    rw [← ha.objective_eq, ← hC.objective_eq] at hle
    have hdiff :
        centeredVarianceObj (blendLaw t α β) - centeredVarianceObj α = t * g t := by
      unfold centeredVarianceObj
      rw [integral_blendLaw t ht.le ht' ha.h₂ hb.h₂,
        blend_mean_formula α β t ht.le ht' ha.firstMoment hb.firstMoment]
      change 2*((1-t)*A+t*B) - ((1-t)^2*M+2*t*(1-t)*K+t^2*N)^2 -
        (2*A-M^2) = t*g t
      dsimp [g, d, e]
      ring
    have hg : 0 ≤ t * g t := hdiff ▸ sub_nonneg.mpr hle
    exact nonneg_of_mul_nonneg_right hg ht
  have hgc : Continuous g := by unfold g; fun_prop
  have hcl : (0:ℝ) ∈ closure (Ioc 0 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  let : Filter.NeBot (𝓝[Ioc (0:ℝ) 1] 0) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hzero : 0 ≤ g 0 :=
    ge_of_tendsto (show ContinuousWithinAt g (Ioc (0:ℝ) 1) 0 from
      hgc.continuousAt.continuousWithinAt)
      (Filter.Eventually.mono self_mem_nhdsWithin (fun t ht => hge t ht.1 ht.2))
  rw [integral_sub ha.h₂ ((integrable_distancePotential α α ha.firstMoment
    ha.firstMoment).const_mul (2 * innerSpaceMean α α)),
    integral_sub hb.h₂ ((integrable_distancePotential β α hb.firstMoment
    ha.firstMoment).const_mul (2 * innerSpaceMean α α)),
    integral_const_mul, integral_const_mul, potential_integral α α ha.firstMoment ha.firstMoment,
    potential_integral β α hb.firstMoment ha.firstMoment, innerSpaceMean_symm β α]
  change A - 2*M*M ≤ B - 2*M*K
  simp [g, d] at hzero
  nlinarith

end FirstVariation

section Bathtub

variable {X : Type*} [MeasurableSpace X]

/-- The unique optimum of the linear cost under the cap `ω` is its
restriction to the sublevel set, whenever that restriction has mass one. -/
theorem capped_linear_cost_bathtub (α ω : Measure X) [IsProbabilityMeasure α]
    (S : Set X) (hS : MeasurableSet S) [IsProbabilityMeasure (ω.restrict S)]
    (hcap : α ≤ ω) (f : X → ℝ) (τ : ℝ)
    (hfa : Integrable f α) (hfs : Integrable f (ω.restrict S))
    (hIn : ∀ x ∈ S, f x ≤ τ) (hOut : ∀ x ∉ S, τ < f x) :
    (∫ x, f x ∂(ω.restrict S)) ≤ (∫ x, f x ∂α) ∧
    ((∫ x, f x ∂α) ≤ (∫ x, f x ∂(ω.restrict S)) → α = ω.restrict S) := by
  let p (x : X) := f x - τ
  have hpA : Integrable p α := hfa.sub (integrable_const τ)
  have hpS : Integrable p (ω.restrict S) := hfs.sub (integrable_const τ)
  have hsplit := integral_add_compl hS hpA
  have hin :
      (∫ x, p x ∂(ω.restrict S)) ≤ (∫ x, p x ∂(α.restrict S)) := by
    have hn : 0 ≤ᵐ[ω.restrict S] fun x => -p x := by
      filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
      exact neg_nonneg.mpr (sub_nonpos.mpr (hIn x hx))
    have h := integral_mono_measure (Measure.restrict_mono (by rfl) hcap)
      hn hpS.neg
    simpa only [integral_neg, neg_le_neg_iff] using h
  have hout : 0 ≤ᵐ[α.restrict Sᶜ] p := by
    filter_upwards [ae_restrict_mem (μ := α) hS.compl] with x hx
    exact sub_nonneg.mpr (hOut x hx).le
  have h0 := integral_nonneg_of_ae hout
  have hnorm (γ : Measure X) [IsProbabilityMeasure γ] (hf : Integrable f γ) :
      (∫ x, p x ∂γ) = (∫ x, f x ∂γ) - τ := by
    unfold p
    rw [integral_sub hf (integrable_const τ)]
    simp
  have hfA := hnorm α hfa
  have hfS := hnorm (ω.restrict S) hfs
  constructor
  · linarith
  · intro hle
    have hz : (∫ x, p x ∂(α.restrict Sᶜ)) = 0 := by linarith
    have hzae := (integral_eq_zero_iff_of_nonneg_ae hout hpA.restrict).1 hz
    have hfalse : ∀ᵐ x ∂(α.restrict Sᶜ), False := by
      filter_upwards [ae_restrict_mem (μ := α) hS.compl, hzae] with x hx hpx
      change f x - τ = 0 at hpx
      linarith [hOut x hx]
    have hR : α.restrict Sᶜ = 0 := by simpa using hfalse
    have hnull : α (Sᶜ) = 0 := by
      simpa using
        congrArg (fun γ : Measure X => γ univ) hR
    have hae : ∀ᵐ x ∂α, x ∈ S := by rwa [ae_iff]
    have hr : α.restrict S = α := Measure.restrict_eq_self_of_ae_mem hae
    apply Measure.eq_of_le_of_isProbabilityMeasure
    rw [← hr]
    exact Measure.restrict_mono (by rfl) hcap

end Bathtub

section SymmetricThreshold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem symmetric_cap_restrict_feasible
    (c : ℝ≥0∞) (S : Set E) (hS : MeasurableSet S) (R : ℝ)
    (hBound : ∀ x ∈ S, ‖x‖ ≤ R) (hSymm : ∀ x : E, -x ∈ S ↔ x ∈ S)
    (hMass : (c • (volume : Measure E)) S = 1) :
    CenteredCappedLaw c ((c • (volume : Measure E)).restrict S) := by
  let ω := c • (volume : Measure E)
  let μ := ω.restrict S
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ
    rwa [Measure.restrict_apply_univ]⟩
  have hInt₂ : Integrable (fun x : E => ‖x‖^2) μ := by
    apply (integrable_const (R^2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
    change ‖‖x‖^2‖ ≤ R^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg x) (hBound x hx) _
  refine ⟨inferInstance, Measure.restrict_le_self, hInt₂, ?_⟩
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hm := L.continuous.measurable
  have hInv : ω.map L = ω := by unfold ω; rw [Measure.map_smul, L.measurePreserving.map_eq]
  have hInvμ : μ.map L = μ := by
    apply Measure.ext
    intro U hU
    rw [Measure.map_apply hm hU]
    change ω.restrict S (L ⁻¹' U) = ω.restrict S U
    rw [Measure.restrict_apply (hm hU), Measure.restrict_apply hU]
    nth_rw 2 [← hInv]
    rw [Measure.map_apply hm (hU.inter hS)]
    congr 1
    ext x
    exact and_congr_right fun _ => (hSymm x).symm
  have hcent : (∫ x : E, x ∂μ) = -(∫ x : E, x ∂μ) := calc
    _ = ∫ x : E, x ∂(μ.map L) := by rw [hInvμ]
    _ = ∫ x : E, -x ∂μ := integral_map hm.aemeasurable continuous_id.aestronglyMeasurable
    _ = _ := integral_neg _
  have hs : (2 : ℝ) • (∫ x : E, x ∂μ) = 0 := by
    rw [two_smul]
    nth_rw 2 [hcent]
    simp
  exact (smul_eq_zero.mp hs).resolve_left (by norm_num)

end SymmetricThreshold

section RadialPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem potential_isometry (μ : Measure E) (L : E ≃ₗᵢ[ℝ] E) (hL : μ.map L = μ)
    (x : E) :
    distancePotential μ (L x) = distancePotential μ x := by
  calc
    _ = ∫ y, ‖L x-y‖ ∂(μ.map L) := by rw [hL]; rfl
    _ = ∫ y, ‖L x-L y‖ ∂μ :=
      integral_map L.continuous.measurable.aemeasurable (by fun_prop)
    _ = _ := by
      unfold distancePotential
      simp_rw [← L.map_sub, L.norm_map]

theorem potential_eq_of_norm_eq (μ : Measure E)
    (h : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    distancePotential μ x = distancePotential μ y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x - y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  simpa only [hL] using (potential_isometry μ L (h L) x).symm

theorem potential_lipschitz (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E => ‖z‖) μ) : LipschitzWith 1 (distancePotential μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [← Real.norm_eq_abs]
  unfold distancePotential
  rw [← integral_sub (integrable_potential_slice μ x hμ) (integrable_potential_slice μ y hμ)]
  refine (norm_integral_le_of_norm_le_const (C := dist x y) ?_).trans_eq (by simp)
  exact Filter.Eventually.of_forall (by
    intro z
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    calc
      _ ≤ dist (x-z) (y-z) := by
        simpa only [dist_eq_norm] using dist_norm_norm_le (x-z) (y-z)
      _ = _ := dist_sub_right _ _ _)

theorem potential_radial_profile (μ : Measure E) [IsProbabilityMeasure μ] [Nontrivial E]
    (hm : Integrable (fun z : E => ‖z‖) μ)
    (h : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ ∀ x : E, distancePotential μ x = ψ (‖x‖^2) := by
  obtain ⟨e, he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  let ψ (s : ℝ) := distancePotential μ (Real.sqrt s • e)
  refine ⟨ψ, (potential_lipschitz μ hm).continuous.comp (by fun_prop), ?_⟩
  intro x
  apply potential_eq_of_norm_eq μ h
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

end RadialPotential

section Shell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If the potential-adjusted radial cost has a compact, convex squared-radius
sublevel whose capped volume is one, the minimizing measure is precisely the
capped volume on the associated concentric shell. -/
theorem minimizing_law_eq_shell_of_radial_sublevel {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (ψ : ℝ → ℝ) (τ : ℝ)
    (hcost : ∀ x : E,
      ‖x‖^2 - 2 * innerSpaceMean μ μ * distancePotential μ x = ψ (‖x‖^2))
    (hconv : ConvexOn ℝ (Ici 0) ψ)
    (hTcompact : IsCompact {s ∈ Ici (0:ℝ) | ψ s ≤ τ})
    (hTnonempty : {s ∈ Ici (0:ℝ) | ψ s ≤ τ}.Nonempty)
    (hMass : (c • (volume : Measure E)) {x : E | ψ (‖x‖^2) ≤ τ} = 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let T := {s ∈ Ici (0:ℝ) | ψ s ≤ τ}
  obtain ⟨a,ha⟩ := hTcompact.exists_isLeast hTnonempty
  obtain ⟨b,hb⟩ := hTcompact.exists_isGreatest hTnonempty
  have heq : T = Icc a b := by
    apply subset_antisymm
    · exact fun x hx => ⟨ha.2 hx, hb.2 hx⟩
    · exact (hconv.convex_le τ).ordConnected.out ha.1 hb.1
  let S := {x : E | ψ (‖x‖^2) ≤ τ}
  have hS : S = {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
    ext x
    change ψ (‖x‖^2) ≤ τ ↔ ‖x‖^2 ∈ Icc a b
    rw [← heq]
    exact ⟨fun hx => ⟨show ‖x‖^2 ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (sq_nonneg ‖x‖), hx⟩, fun hx => hx.2⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : E => ‖x‖^2))).measurableSet
  have hν := symmetric_cap_restrict_feasible c S hSm (Real.sqrt b)
    (fun x hx => by
      rw [hS] at hx
      exact Real.le_sqrt_of_sq_le hx.2)
    (fun x => by simp [S]) hMass
  let f (x : E) := ‖x‖^2 - 2 * innerSpaceMean μ μ * distancePotential μ x
  let := hμ.probability
  let := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ((c • (volume : Measure E)).restrict S) := hν.h₂.sub
    ((integrable_distancePotential _ μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ (c • volume) S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have hEq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  exact ⟨a,b,ha.1.1,hb.2 ha.1,hEq.trans (congrArg ((c • volume).restrict) hS)⟩

end Shell

theorem continuous_cdf_of_no_singleton_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) : Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.2
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hm := StieltjesFunction.measure_singleton (cdf μ) x
  rw [measure_cdf, h x, eq_comm, ENNReal.ofReal_eq_zero] at hm
  have hl := (monotone_cdf μ).leftLim_le (le_refl x)
  linarith

theorem level_for_atomless_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x, μ {x} = 0) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ x, μ (Iic x) = ENNReal.ofReal p := by
  have hc := continuous_cdf_of_no_singleton_mass μ h
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hp')).exists
  have hab : a ≤ b := by
    by_contra! hba
    have hcomp := monotone_cdf μ hba.le
    exact (not_le_of_gt (ha.trans hb)) hcomp
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨x, (ofReal_cdf μ x).symm.trans (congrArg ENNReal.ofReal hx)⟩


theorem unit_prefix_of_atomless_finite (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ x, μ {x} = 0) (hMass : 1 < μ univ) :
    ∃ x, μ (Iic x) = 1 := by
  let m := μ univ
  have hm₀ : m ≠ 0 := (zero_lt_one.trans hMass).ne'
  have hmT : m ≠ ∞ := measure_ne_top μ univ
  let ν := m⁻¹ • μ
  let : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm₀ hmT⟩
  let p := (m⁻¹).toReal
  have hp₀ : 0 < p :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hmT) (ENNReal.inv_ne_top.mpr hm₀)
  have hp₁ : p < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hm₀) (by simp)).2
      (ENNReal.inv_lt_one.2 hMass)
  obtain ⟨x,hx⟩ := level_for_atomless_probability ν (by
    intro x
    change (m⁻¹ • μ) {x} = 0
    simp [h x]) p hp₀ hp₁
  have hx' : m⁻¹ * μ (Iic x) = m⁻¹ := by
    change (m⁻¹ • μ) (Iic x) = ENNReal.ofReal (m⁻¹).toReal at hx
    rwa [Measure.smul_apply, smul_eq_mul,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hm₀)] at hx
  refine ⟨x, ?_⟩
  calc
    _ = m * (m⁻¹ * μ (Iic x)) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hm₀ hmT, one_mul]
    _ = 1 := by rw [hx', ENNReal.mul_inv_cancel hm₀ hmT]

theorem threshold_of_finite_upper_sublevel {X : Type*} [MeasurableSpace X]
    (ω : Measure X) (f : X → ℝ) (hf : Measurable f) (T : ℝ)
    [IsFiniteMeasure (ω.restrict {x | f x ≤ T})]
    (hNull : ∀ τ, ω {x | f x = τ} = 0) (hMore : 1 < ω {x | f x ≤ T}) :
    ∃ τ < T, ω {x | f x ≤ τ} = 1 := by
  let S := {x | f x ≤ T}
  let ν := (ω.restrict S).map f
  have hν : 1 < ν univ := by
    unfold ν
    rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hn (t : ℝ) : ν {t} = 0 := by
    unfold ν
    rw [Measure.map_apply hf (measurableSet_singleton t),
      Measure.restrict_apply (hf (measurableSet_singleton t))]
    exact measure_mono_null (fun x hx => hx.1) (hNull t)
  obtain ⟨τ,hτ⟩ := unit_prefix_of_atomless_finite ν hn hν
  unfold ν at hτ
  rw [Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic)] at hτ
  have hlt : τ < T := by
    by_contra! hle
    rw [inter_eq_right.mpr (show S ⊆ f ⁻¹' Iic τ from fun x hx => hx.trans hle)] at hτ
    exact (ne_of_gt hMore) hτ
  rw [inter_eq_left.mpr (show f ⁻¹' Iic τ ⊆ S from fun x hx => hx.trans hlt.le)] at hτ
  exact ⟨τ,hlt,hτ⟩


theorem nonnegative_strictConvex_fiber_two (ψ : ℝ → ℝ) (τ : ℝ)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ a b : ℝ, ∀ x : ℝ, 0 ≤ x → ψ x = τ → x = a ∨ x = b := by
  have hno {l m r : ℝ} (h₀ : 0 ≤ l) (hlm : l < m) (hmr : m < r)
      (hl : ψ l = τ) (hm : ψ m = τ) (hr : ψ r = τ) : False := by
    have hs : m ∈ openSegment ℝ l r := by
      rw [openSegment_eq_Ioo (hlm.trans hmr)]
      exact ⟨hlm,hmr⟩
    have h := hψ.lt_on_openSegment (mem_Ici.mpr h₀)
      (mem_Ici.mpr (h₀.trans (hlm.trans hmr).le)) (hlm.trans hmr).ne hs
    rw [hl,hm,hr,max_self] at h
    exact (lt_irrefl _) h
  by_cases ha : ∃ a : ℝ, 0 ≤ a ∧ ψ a = τ
  · obtain ⟨a,ha₀,haτ⟩ := ha
    by_cases hb : ∃ b : ℝ, 0 ≤ b ∧ ψ b = τ ∧ b ≠ a
    · obtain ⟨b,hb₀,hbτ,hba⟩ := hb
      refine ⟨a,b,?_⟩
      intro x hx₀ hxτ
      by_contra! h
      rcases lt_or_gt_of_ne hba with hba' | hab'
      · rcases lt_or_gt_of_ne h.1 with hxa | hax
        · rcases lt_or_gt_of_ne h.2 with hxb | hbx
          · exact hno hx₀ hxb hba' hxτ hbτ haτ
          · exact hno hb₀ hbx hxa hbτ hxτ haτ
        · exact hno hb₀ hba' hax hbτ haτ hxτ
      · rcases lt_or_gt_of_ne h.2 with hxb | hbx
        · rcases lt_or_gt_of_ne h.1 with hxa | hax
          · exact hno hx₀ hxa hab' hxτ haτ hbτ
          · exact hno ha₀ hax hxb haτ hxτ hbτ
        · exact hno ha₀ hab' hbx haτ hbτ hxτ
    · refine ⟨a,a,?_⟩
      intro x hx₀ hxτ
      by_contra! h
      exact hb ⟨x,hx₀,hxτ,h.1⟩
  · exact ⟨0,0,fun x hx₀ hxτ => (ha ⟨x,hx₀,hxτ⟩).elim⟩

section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem radial_strictConvex_levels_null (ψ : ℝ → ℝ)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) (τ : ℝ) :
    volume {x : E | ψ (‖x‖^2) = τ} = 0 := by
  obtain ⟨a,b,hab⟩ := nonnegative_strictConvex_fiber_two ψ τ hψ
  have hs : {x : E | ψ (‖x‖^2) = τ} ⊆ Metric.sphere 0 (Real.sqrt a) ∪
      Metric.sphere 0 (Real.sqrt b) := by
    intro x hx
    obtain h | h := hab (‖x‖^2) (sq_nonneg _) hx
    · left
      rw [Metric.mem_sphere, dist_zero_right, ← h, Real.sqrt_sq (norm_nonneg _)]
    · right
      rw [Metric.mem_sphere, dist_zero_right, ← h, Real.sqrt_sq (norm_nonneg _)]
  exact measure_mono_null hs (measure_union_null
    (Measure.addHaar_sphere volume _ _) (Measure.addHaar_sphere volume _ _))


/-- Any continuous, coercive, strictly convex squared-radius profile has
a probability-volume sublevel under a finite positive cap of infinite total mass. -/
theorem radial_coercive_unit_threshold (c : ℝ≥0∞) (hc : c < ∞)
    (hc₀ : c ≠ 0)
    (ψ : ℝ → ℝ) (hcont : Continuous ψ) (hcoerce : Tendsto ψ atTop atTop)
    (hψ : StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ τ : ℝ, (c • (volume : Measure E)) {x | ψ (‖x‖^2) ≤ τ} = 1 ∧
      IsCompact {s ∈ Ici (0:ℝ) | ψ s ≤ τ} ∧
      {s ∈ Ici (0:ℝ) | ψ s ≤ τ}.Nonempty := by
  let ω := c • (volume : Measure E)
  have hinf : ω univ = ∞ := by
    unfold ω
    rw [Measure.smul_apply, smul_eq_mul, measure_univ_of_isAddLeftInvariant,
      ENNReal.mul_top hc₀]
  let f (x : E) := ψ (‖x‖^2)
  have hf : Continuous f := hcont.comp (by fun_prop)
  have hmono : Monotone (fun t : ℝ => {x | f x ≤ t}) := fun a b hab x hx => hx.trans hab
  have hUnion : (⋃ t : ℝ, {x | f x ≤ t}) = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨f x, show f x ≤ f x from le_rfl⟩⟩
  have hlim : Tendsto (fun t : ℝ => ω {x | f x ≤ t}) atTop (𝓝 ∞) := by
    rw [← hinf, ← hUnion]
    exact tendsto_measure_iUnion_atTop hmono
  obtain ⟨T,hT⟩ := (hlim.eventually (Ioi_mem_nhds (by simp : (1:ℝ≥0∞) < ∞))).exists
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hcoerce.eventually (eventually_gt_atTop T))
  let S := {x | f x ≤ T}
  have hSBound : S ⊆ Metric.closedBall 0 (Real.sqrt (max R 0)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    by_contra! hr
    exact not_lt_of_ge hx (hR _ ((le_max_left R 0).trans hr.le))
  have hScompact : IsCompact S :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_Iic.preimage hf) hSBound
  let : IsFiniteMeasure (ω.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    change c * volume S < ∞
    exact ENNReal.mul_lt_top hc hScompact.measure_lt_top⟩
  obtain ⟨τ,hτT,hτ⟩ := threshold_of_finite_upper_sublevel ω f hf.measurable T
    (by intro τ; simp [ω, f, radial_strictConvex_levels_null ψ hψ τ]) hT
  refine ⟨τ,hτ,?_,?_⟩
  · have hClosed : IsClosed {s ∈ Ici (0:ℝ) | ψ s ≤ τ} :=
      isClosed_Ici.inter (isClosed_Iic.preimage hcont)
    refine (isCompact_Icc (a := (0:ℝ)) (b := R)).of_isClosed_subset hClosed ?_
    intro s hs
    refine ⟨hs.1,?_⟩
    by_contra! hr
    exact not_lt_of_ge hs.2 (hτT.trans (hR s hr.le))
  · have hne : {x | f x ≤ τ}.Nonempty := by
      by_contra! hn
      rw [hn, measure_empty] at hτ
      exact zero_ne_one hτ
    obtain ⟨x,hx⟩ := hne
    exact ⟨‖x‖^2,mem_Ici.mpr (sq_nonneg _),hx⟩

end Radial


section FinalShapeBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
theorem potential_upper_by_first_moment (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    distancePotential μ x ≤ ‖x‖ + ∫ z, ‖z‖ ∂μ := by
  unfold distancePotential
  have hi := integral_mono (integrable_potential_slice μ x hm)
    ((integrable_const ‖x‖).add hm) (fun y => norm_sub_le x y)
  change (∫ y, ‖x-y‖ ∂μ) ≤ (∫ y, ‖x‖ + ‖y‖ ∂μ) at hi
  rw [integral_add (integrable_const ‖x‖) hm, integral_const] at hi
  simpa using hi

theorem coercive_adjusted_radial_profile (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun z : E => ‖z‖) μ) (ψ : ℝ → ℝ)
    (hcost : ∀ x : E, ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x = ψ (‖x‖^2)) :
    Tendsto ψ atTop atTop := by
  obtain ⟨u,hu⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  let M := innerSpaceMean μ μ
  let A := ∫ z, ‖z‖ ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  refine tendsto_atTop.2 fun T => Filter.eventually_atTop.2 ⟨max ((4*M+1)^2) (2*(T+2*M*A)),?_⟩
  intro s hs
  have hs₀ : 0 ≤ s := (sq_nonneg (4*M+1)).trans ((le_max_left _ _).trans hs)
  let r := Real.sqrt s
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 4*M+1 ≤ r := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hs)
  have hrs : r^2 = s := Real.sq_sqrt hs₀
  let x := r • u
  have hx : ‖x‖ = r := by simp [x, norm_smul, hu, Real.norm_of_nonneg hr₀]
  have hc := hcost x
  rw [hx, hrs] at hc
  have hp := potential_upper_by_first_moment μ hm x
  rw [hx] at hp
  have hp' : distancePotential μ x ≤ r + A := hp
  have hbound : 2*M*r ≤ s/2 := by
    nlinarith [mul_nonneg hr₀ (show 0 ≤ r-4*M by linarith)]
  have hst : 2*(T+2*M*A) ≤ s := (le_max_right _ _).trans hs
  change s - 2*M*distancePotential μ x = ψ s at hc
  nlinarith [mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2*M by positivity)]

/-- The shell shape follows from strict convexity of the adjusted
squared-radius profile. The proof itself supplies radiality, sublevel
existence, uniqueness of the bathtub minimizer, and the shell reduction. -/
theorem pair_variance_minimizer_shell_if_profile_strictly_convex
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hconv : ∀ ψ : ℝ → ℝ, Continuous ψ →
      (∀ x : E, ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x = ψ (‖x‖^2)) →
      StrictConvexOn ℝ (Ici 0) ψ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let := hμ.probability
  obtain ⟨φ,hCont,hProfile⟩ := potential_radial_profile μ hμ.firstMoment
    (pair_variance_minimizer_rotation_invariant hμ hmin)
  let ψ (s : ℝ) := s - 2*innerSpaceMean μ μ*φ s
  have hψ : Continuous ψ := by
    unfold ψ
    exact continuous_id.sub (continuous_const.mul hCont)
  have hcost (x : E) : ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x =
      ψ (‖x‖^2) := by rw [hProfile x]
  have hcoerce := coercive_adjusted_radial_profile μ hμ.firstMoment ψ hcost
  have hsconv := hconv ψ hψ hcost
  obtain ⟨τ,hMass,hCompact,hNonempty⟩ :=
    radial_coercive_unit_threshold (E := E) c hc hc₀ ψ hψ hcoerce hsconv
  exact minimizing_law_eq_shell_of_radial_sublevel hμ hmin ψ τ hcost hsconv.convexOn
    hCompact hNonempty hMass

end FinalShapeBridge

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_rotation_invariant
#print axioms VarianceCut.pair_variance_minimizer_first_variation
#print axioms VarianceCut.radial_coercive_unit_threshold
#print axioms VarianceCut.pair_variance_minimizer_shell_if_profile_strictly_convex



end NativeLow
