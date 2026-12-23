/- SPDX-License-Identifier: MIT -/
import PlanarRegularizedRadialCalculusNarrow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
namespace VarianceKernelAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasure μ]

noncomputable def kernelAverage (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f (x-y) ∂μ

theorem derivative_under_translate_integral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (B : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hBound : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (x : E) :
    HasFDerivAt (fun z => ∫ y, f (z-y) ∂μ) (∫ y, fderiv ℝ f (x-y) ∂μ) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (bound := fun _ => B) (s := univ) (F' := fun z y => fderiv ℝ f (z-y))
    (by simp)
  · exact Filter.Eventually.of_forall fun z => (hInt z).aestronglyMeasurable
  · exact hInt x
  · exact ((hf.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y z _ => hBound (z-y)
  · exact integrable_const B
  · exact Filter.Eventually.of_forall (by
      intro y z _
      have h := ((hf.differentiable (by norm_num) (z-y)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const y)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h)

set_option backward.isDefEq.respectTransparency false in
theorem laplacian_under_translate_integral
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (B₁ B₂ : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂) :
    Δ (kernelAverage μ f) = kernelAverage μ (Δ f) := by
  let Q := E →L[ℝ] E →L[ℝ] ℝ
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  let b := stdOrthonormalBasis ℝ E
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfi₁ (x : E) : Integrable (fun y => fderiv ℝ f (x-y)) μ :=
    (integrable_const B₁).mono' ((hfd.continuous).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₁ (x-y))
  have hfi₂ (x : E) : Integrable (fun y => (fderiv ℝ (fderiv ℝ f) (x-y) : Q)) μ :=
    (integrable_const B₂).mono' ((hfd.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₂ (x-y))
  have hd₁ : fderiv ℝ (kernelAverage μ f) = fun x => ∫ y, fderiv ℝ f (x-y) ∂μ :=
    funext fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
      B₁ hInt hB₁ x).fderiv
  have hd₂ : fderiv ℝ (fderiv ℝ (kernelAverage μ f)) =
      fun x => ∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ := by
    rw [hd₁]
    exact funext fun x => (derivative_under_translate_integral μ (fderiv ℝ f)
      hfd B₂ hfi₁ hB₂ x).fderiv
  have hApp (x v : E) :
      ((∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ) v) v =
        ∫ y, (fderiv ℝ (fderiv ℝ f) (x-y) v) v ∂μ := by
    rw [ContinuousLinearMap.integral_apply (hfi₂ x) v,
      ContinuousLinearMap.integral_apply ((hfi₂ x).apply_continuousLinearMap v) v]
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  unfold kernelAverage
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp_rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (fderiv ℝ (fderiv ℝ fun z => ∫ y, f (z-y) ∂μ)) =
     (fun z => ∫ y, fderiv ℝ (fderiv ℝ f) (z-y) ∂μ) from hd₂]
  change (∑ i, ((∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ) (b i)) (b i)) =
    ∫ y, ∑ i, (fderiv ℝ (fderiv ℝ f) (x-y) (b i)) (b i) ∂μ
  simp_rw [hApp]
  rw [integral_finsetSum]
  intro i _
  exact ((hfi₂ x).apply_continuousLinearMap (b i)).apply_continuousLinearMap (b i)

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_two_kernelAverage
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (B₁ B₂ : ℝ)
    (hInt : ∀ x : E, Integrable (fun y => f (x-y)) μ)
    (hB₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hB₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂) :
    ContDiff ℝ 2 (kernelAverage μ f) := by
  let Q := E →L[ℝ] E →L[ℝ] ℝ
  let : NormedAddCommGroup Q := ContinuousLinearMap.toNormedAddCommGroup
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfi₁ (x : E) : Integrable (fun y => fderiv ℝ f (x-y)) μ :=
    (integrable_const B₁).mono' ((hfd.continuous).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₁ (x-y))
  have hfi₂ (x : E) : Integrable (fun y => (fderiv ℝ (fderiv ℝ f) (x-y) : Q)) μ :=
    (integrable_const B₂).mono' ((hfd.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hB₂ (x-y))
  have hd₁ : fderiv ℝ (kernelAverage μ f) = fun x => ∫ y, fderiv ℝ f (x-y) ∂μ :=
    funext fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
      B₁ hInt hB₁ x).fderiv
  have hd₂ : fderiv ℝ (fderiv ℝ (kernelAverage μ f)) =
      fun x => ∫ y, fderiv ℝ (fderiv ℝ f) (x-y) ∂μ := by
    rw [hd₁]
    exact funext fun x => (derivative_under_translate_integral μ (fderiv ℝ f)
      hfd B₂ hfi₁ hB₂ x).fderiv
  have hdc₂ : Continuous (fderiv ℝ (fderiv ℝ (kernelAverage μ f))) := by
    rw [hd₂]
    exact continuous_of_dominated (fun x => (hfi₂ x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => hB₂ (x-y)) (integrable_const B₂)
      (Filter.Eventually.of_forall fun y => (hfd.continuous_fderiv (by norm_num)).comp
        (continuous_id.sub continuous_const))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (derivative_under_translate_integral μ f (hf.of_le (by norm_num))
    B₁ hInt hB₁ x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_, hdc₂⟩⟩
  rw [hd₁]
  exact fun x => (derivative_under_translate_integral μ (fderiv ℝ f) hfd
    B₂ hfi₁ hB₂ x).differentiableAt

end VarianceKernelAverage
namespace VarianceRegularizedAverage

open MeasureTheory VarianceRadialCalculus VarianceKernelAverage
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ E] in
theorem regularized_norm_translate_integrable
    (ε : ℝ) (he : 0 < ε) (hm : Integrable (fun y : E => ‖y‖) μ) (x : E) :
    Integrable (fun y => radialPower ε (1/2) (x-y)) μ := by
  have ht : Continuous (fun y => radialPower ε (1/2) (x-y)) :=
    (radialPower_smooth ε (1/2) he).continuous.comp (continuous_const.sub continuous_id)
  apply ((integrable_const (‖x‖+Real.sqrt ε)).add hm).mono' ht.aestronglyMeasurable
  exact Filter.Eventually.of_forall (by
    intro y
    change ‖(‖x-y‖^2+ε)^(1/2:ℝ)‖ ≤ ‖x‖+Real.sqrt ε+‖y‖
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := norm_sub_le x y
    have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt he.le
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ ‖x‖+‖y‖+‖x-y‖ by positivity),
      mul_nonneg hs (show 0 ≤ ‖x‖+‖y‖ by positivity)])

theorem laplacian_radialPower_average (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2)
    (hInt : ∀ x : E, Integrable (fun y => radialPower ε p (x-y)) μ) :
    ContDiff ℝ 2 (kernelAverage μ (radialPower ε p)) ∧
    Δ (kernelAverage μ (radialPower ε p)) = kernelAverage μ (Δ (radialPower (E := E) ε p)) := by
  have h₁ : fderiv ℝ (radialPower ε p) = grad (E := E) ε p :=
    funext fun x => (radialPower_hasFDerivAt ε p he x).fderiv
  have h₂ : fderiv ℝ (grad ε p) = gradDer (E := E) ε p :=
    funext fun x => (radialPower_grad_hasFDerivAt ε p he x).fderiv
  have hB₁ : ∀ x : E, ‖fderiv ℝ (radialPower ε p) x‖ ≤ |2*p| * ε^(p-1/2) := by
    rw [h₁]
    exact radialPower_grad_uniform ε p he hp
  have hB₂ : ∀ x : E, ‖fderiv ℝ (fderiv ℝ (radialPower ε p)) x‖ ≤
      (|2*p|+|4*p*(p-1)|)*ε^(p-1) := by
    rw [h₁,h₂]
    exact radialPower_gradDer_uniform ε p he hp
  exact ⟨contDiff_two_kernelAverage μ _ (radialPower_smooth ε p he) _ _ hInt hB₁ hB₂,
    laplacian_under_translate_integral μ _ (radialPower_smooth ε p he) _ _ hInt hB₁ hB₂⟩
omit [FiniteDimensional ℝ E] in
theorem regularized_norm_kernel_average_bound (ε : ℝ) (he : 0 < ε)
    (hm : Integrable (fun y : E => ‖y‖) μ) (x : E) :
    kernelAverage μ (fun w : E => ‖w‖) x ≤ kernelAverage μ (radialPower ε (1/2)) x ∧
    kernelAverage μ (radialPower ε (1/2)) x ≤
      kernelAverage μ (fun w : E => ‖w‖) x + μ.real Set.univ * Real.sqrt ε := by
  have hin := regularized_norm_translate_integrable μ ε he hm x
  have hin' : Integrable (fun y : E => ‖x-y‖) μ := by
    apply ((integrable_const ‖x‖).add hm).mono'
      ((continuous_const.sub continuous_id).norm.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (by
      intro y
      change ‖‖x-y‖‖ ≤ ‖x‖+‖y‖
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le x y)
  have hmax : ∀ y : E, radialPower ε (1/2) (x-y) ≤ ‖x-y‖+Real.sqrt ε := by
    intro y
    unfold radialPower
    rw [←Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hcross : 0 ≤ ‖x-y‖*Real.sqrt ε := by positivity
    nlinarith [Real.sq_sqrt he.le]
  unfold kernelAverage
  constructor
  · apply integral_mono hin' hin
    intro y
    change ‖x-y‖ ≤ (‖x-y‖^2+ε)^(1/2:ℝ)
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h := integral_mono hin (hin'.add (integrable_const (Real.sqrt ε))) hmax
    have h' : _ ≤ ∫ y, ‖x-y‖+Real.sqrt ε ∂μ := h
    rw [integral_add hin' (integrable_const (Real.sqrt ε)), integral_const] at h'
    exact h'


omit [IsFiniteMeasure μ] [FiniteDimensional ℝ E] in
theorem kernelAverage_radial (k : E → ℝ) (hk : Continuous k)
    (hkr : ∀ {x y : E}, ‖x‖ = ‖y‖ → k x = k y)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    kernelAverage μ k x = kernelAverage μ k y := by
  let L : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ ({x-y} : Set E)).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub hxy
  unfold kernelAverage
  calc
    _ = ∫ z, k (L x-L z) ∂μ := by
      congr 1
      funext z
      apply hkr
      rw [← L.map_sub, L.norm_map]
    _ = ∫ z, k (L x-z) ∂(μ.map L) := by
      have hk' : Continuous (fun z : E => k (L x-z)) :=
        hk.comp (continuous_const.sub continuous_id)
      exact (integral_map (μ := μ) L.continuous.measurable.aemeasurable
        (f := fun z => k (L x-z)) hk'.aestronglyMeasurable).symm
    _ = _ := by rw [hμ L,hL]
end VarianceRegularizedAverage
#print axioms VarianceRegularizedAverage.laplacian_radialPower_average
#print axioms VarianceRegularizedAverage.regularized_norm_kernel_average_bound
#print axioms VarianceRegularizedAverage.kernelAverage_radial
