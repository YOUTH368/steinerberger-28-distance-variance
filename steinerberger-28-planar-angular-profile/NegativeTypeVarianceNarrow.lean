/- SPDX-License-Identifier: MIT -/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
set_option warningAsError true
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
end Deficit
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
end MidpointEuclidean
section Rotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def centeredVarianceObj (μ : Measure E) : ℝ :=
  2 * (∫ z, ‖z‖^2 ∂μ) - (innerSpaceMean μ μ)^2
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
section LocalVariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def pairDistanceVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) - (innerSpaceMean μ μ)^2
end LocalVariance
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
end RadialPotential
section Dilate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pairDistanceVariance_map_positive_smul (α : Measure E) [IsProbabilityMeasure α]
    {t : ℝ} (ht : 0 < t) :
    pairDistanceVariance (α.map (fun z : E => t • z)) = t^2 * pairDistanceVariance α := by
  let g (z : E) := t • z
  have hg : Measurable g := (continuous_const.smul continuous_id).measurable
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := α.prod α)
  have hdist : ∀ p : E × E, ‖g p.1 - g p.2‖ = t*‖p.1-p.2‖ := by
    intro p
    dsimp [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  change pairDistanceVariance (α.map g) = _
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map α α hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂α.prod α)^2 =
   t^2 * ((∫ p : E × E, ‖p.1-p.2‖^2 ∂α.prod α) -
    (∫ p : E × E, ‖p.1-p.2‖ ∂α.prod α)^2)
  simp_rw [hdist, mul_pow, MeasureTheory.integral_const_mul]
  ring
end Dilate
#print axioms inner_space_distance_negative_type
#print axioms distance_mean_deficit
#print axioms centered_objective_eq_pair_variance
#print axioms potential_eq_of_norm_eq
#print axioms pairDistanceVariance_map_positive_smul
end VarianceCut
