import PlanarNativeSlice01

set_option warningAsError true
namespace NativeLow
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

namespace VarianceLocalConcavity

theorem strictConcaveOn_of_quadratic_corrections
    (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlocal : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ n, ConcaveOn ℝ (Icc 0 T) (fun x => F n x + c*x^2)) :
    StrictConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let T := max x y + 1
  have hT : 0 < T := by
    have hh : x ≤ max x y := le_max_left _ _
    change 0 ≤ x at hx
    dsimp [T]
    linarith
  obtain ⟨c, hc, hconc⟩ := hlocal T hT
  have hxT : x ∈ Icc 0 T := ⟨hx, le_trans (le_max_left _ _) (by dsimp [T]; linarith)⟩
  have hyT : y ∈ Icc 0 T := ⟨hy, le_trans (le_max_right _ _) (by dsimp [T]; linarith)⟩
  have hzT : a • x + b • y ∈ Icc 0 T := (convex_Icc _ _) hxT hyT ha.le hb.le hab
  have hlim' (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun n => F n z + c*z^2) atTop (𝓝 (f z + c*z^2)) :=
    (hlim z hz).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto (((hlim' x hx).const_smul a).add ((hlim' y hy).const_smul b))
    (hlim' (a • x + b • y) hzT.1)
      (Eventually.of_forall fun n => (hconc n).2 hxT hyT ha.le hb.le hab)
  have hsq : (a • x+b • y)^2 < a • x^2+b • y^2 :=
    (strictConvexOn_pow (n:=2) le_rfl).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hle hsq ⊢
  nlinarith [mul_lt_mul_of_pos_left hsq hc]

end VarianceLocalConcavity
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

theorem smul_pair_laplacian_average (ε p q a b : ℝ) (he : 0 < ε) (hp : p ≤ 0) (hq : q ≤ 0) :
    ContDiff ℝ 2 (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) ∧
    Δ (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) =
      kernelAverage μ (Δ (a • radialPower (E := E) ε p + b • radialPower ε q)) := by
  let U := radialPower (E := E) ε p
  let W := radialPower (E := E) ε q
  let g := a • U + b • W
  have hu : ContDiff ℝ 2 U := radialPower_smooth ε p he
  have hw : ContDiff ℝ 2 W := radialPower_smooth ε q he
  have hg : ContDiff ℝ 2 g := (hu.const_smul a).add (hw.const_smul b)
  have hgInt (x : E) : Integrable (fun y => g (x-y)) μ :=
    ((integrable_negative_radial_translate ε he p hp x).const_mul a).add
      ((integrable_negative_radial_translate ε he q hq x).const_mul b)
  have fderiv_g : fderiv ℝ g = a • grad (E := E) ε p + b • grad ε q := by
    funext x
    have hh : HasFDerivAt g (a • grad ε p x + b • grad ε q x) x :=
      (((radialPower_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have fderiv2_g : fderiv ℝ (fderiv ℝ g) = a • gradDer (E := E) ε p + b • gradDer ε q := by
    rw [fderiv_g]
    funext x
    have hh : HasFDerivAt ((fun y => a • grad ε p y) + fun y => b • grad ε q y)
        (a • gradDer ε p x + b • gradDer ε q x) x :=
      (((radialPower_grad_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_grad_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have goal (P : Prop)
      (aResult : (∀ x, ‖fderiv ℝ g x‖ ≤ ‖a‖*(|2*p| * ε^(p-1/2)) + ‖b‖*(|2*q| * ε^(q-1/2))) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
          ‖a‖*((|2*p|+|4*p*(p-1)|)*ε^(p-1)) + ‖b‖*((|2*q|+|4*q*(q-1)|)*ε^(q-1))) → P) : P := by
    apply aResult
    · rw [fderiv_g]
      intro x
      change ‖a • grad ε p x + b • grad ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
    · rw [fderiv2_g]
      intro x
      change ‖a • gradDer ε p x + b • gradDer ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
  constructor
  · exact goal _ (contDiff_two_kernelAverage μ g hg _ _ hgInt)
  · exact goal _ (laplacian_under_translate_integral μ g hg _ _ hgInt)

theorem bilaplacian_regularized_norm_average (ε : ℝ) (he : 0 < ε)
    (hm : Integrable (fun y : E => ‖y‖) μ) :
    Δ (Δ (kernelAverage μ (radialPower ε (1/2)))) =
      kernelAverage μ (Δ (Δ (radialPower (E := E) ε (1/2)))) := by
  rw [(laplacian_radialPower_average μ ε (1/2) he le_rfl (regularized_norm_translate_integrable μ ε he hm)).2]
  have h := (smul_pair_laplacian_average μ ε (-1/2) (-3/2)
    ((Module.finrank ℝ E : ℝ)-1) ε he (by norm_num) (by norm_num)).2
  rwa [←laplacian_regularized_norm ε he] at h

theorem bilaplacian_regularized_norm_average_negative (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (x : E) (S : ℝ) (hMass : 0 < μ (Metric.closedBall 0 S)) :
    (Δ (Δ (kernelAverage μ (radialPower ε (1/2))))) x < 0 := by
  rw [bilaplacian_regularized_norm_average μ ε he hm]
  exact integrated_regularized_bilaplacian_negative ε he he₁ hd x ‖x‖ S le_rfl hMass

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

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem positive_mass_closedBall [IsProbabilityMeasure μ] :
    ∃ S : ℝ, 0 < μ (Metric.closedBall (0:E) S) := by
  by_contra! h
  have hz (n : ℕ) : μ (Metric.closedBall (0:E) n) = 0 := nonpos_iff_eq_zero.mp (h n)
  have hAll : (⋃ n : ℕ, Metric.closedBall (0:E) n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n,hn⟩
  have hNull := measure_iUnion_null hz
  rw [hAll, measure_univ] at hNull
  exact one_ne_zero hNull

theorem strictConcaveOn_kernelAverage_norm_squared_radius [IsProbabilityMeasure μ]
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) (e : E) (he : ‖e‖ = 1) :
    StrictConcaveOn ℝ (Set.Ici 0)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)) := by
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨S,hS⟩ := positive_mass_closedBall (μ := μ)
  apply VarianceLocalConcavity.strictConcaveOn_of_quadratic_corrections P F
  · intro s _
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm (Real.sqrt s • e)).2
  · intro T hT
    let d : ℝ := Module.finrank ℝ E
    let K := μ.real (Metric.closedBall (0:E) S) *
      ((d-1)*(d-3)*((Real.sqrt T+S)^2+1)^(-3/2:ℝ))
    let c := K/(8*d*(d+2))
    have hd' : 4 ≤ d := by unfold d; exact_mod_cast hd
    have hK : 0 < K := by
      exact mul_pos (ENNReal.toReal_pos hS.ne' (measure_ne_top μ _))
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _))
    have hc : 0 < c := div_pos hK (by positivity)
    refine ⟨c,hc,?_⟩
    intro n
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U := (laplacian_radialPower_average μ (ε n) (1/2)
      (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((d-1) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2)
        (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n)]
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) (d-1) (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (d-1)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := d) (by linarith) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      exact laplacian_radial_restriction U hU e he hUr r hr
    · intro r hr hrT
      rw [← laplacian_radial_restriction V hV e he hVr r hr]
      change (Δ (Δ U)) (r • e) ≤ _
      rw [bilaplacian_regularized_norm_average μ (ε n) (hε n) hm]
      have hBound : ‖r • e‖ ≤ Real.sqrt T := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      have hh := integrated_regularized_bilaplacian_uniform_bound (μ := μ)
        (ε n) (hε n) (hε₁ n) hd (r • e) (Real.sqrt T) S hBound
      change _ ≤ -8*d*(d+2)*(K/(8*d*(d+2)))
      have hcancel : -8*d*(d+2)*(K/(8*d*(d+2))) = -K := by
        field_simp
      rw [hcancel]
      change (∫ y, (Δ (Δ (radialPower (E := E) (ε n) (1/2)))) (r • e-y) ∂μ) ≤ -K
      refine hh.trans_eq ?_
      unfold K d
      ring


end VarianceRegularizedAverage
#print axioms VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius
#print axioms VarianceRegularizedAverage.bilaplacian_regularized_norm_average_negative


end NativeLow
