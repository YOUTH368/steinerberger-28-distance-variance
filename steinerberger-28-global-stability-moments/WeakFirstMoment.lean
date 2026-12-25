import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace BoundedContinuousFunction

noncomputable section
namespace GlobalVarianceStability

def clip (R y : ℝ) : ℝ := max (-R) (min R y)

theorem continuous_clip (R : ℝ) : Continuous (clip R) := by
  unfold clip
  fun_prop

theorem abs_clip_le {R : ℝ} (hR : 0 ≤ R) (y : ℝ) : |clip R y| ≤ R := by
  rw [abs_le]
  unfold clip
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clip_error_le_sq_div {R : ℝ} (hR : 0 < R) (y : ℝ) :
    |y - clip R y| ≤ y^2 / R := by
  rw [le_div_iff₀ hR]
  unfold clip
  by_cases hy : y ≤ -R
  · rw [min_eq_right (by linarith), max_eq_left hy, abs_of_nonpos (by linarith)]
    have hh := mul_nonneg (show 0≤-y by linarith) (show 0≤-R-y by linarith)
    nlinarith
  · by_cases hz : y ≤ R
    · rw [min_eq_right hz, max_eq_right (by linarith), sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      have hh := mul_nonneg (show 0≤y by linarith) (show 0≤y-R by linarith)
      nlinarith

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem integrable_of_sq {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hsq : Integrable (fun x => f x ^ 2) μ) :
    Integrable f μ := by
  apply (hsq.add (integrable_const (1:ℝ))).mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  change |f x| ≤ f x^2 + 1
  rcases le_total 0 (f x) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg (f x - 1)]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (f x + 1)]

def clipBC (f : X → ℝ) (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => clip R (f x), (continuous_clip R).comp hf⟩
    (2*R) (by
      intro x y
      change dist (clip R (f x)) (clip R (f y)) ≤ 2*R
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [abs_clip_le hR (f x), abs_clip_le hR (f y)]))

theorem integral_clip_error {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Continuous f)
    (hsq : Integrable (fun x => f x ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    |(∫ x, f x ∂μ) - (∫ x, clip R (f x) ∂μ)| ≤ (∫ x, f x ^ 2 ∂μ) / R := by
  have hfi := integrable_of_sq hf.measurable hsq
  have hci : Integrable (fun x => clip R (f x)) μ := by
    apply (integrable_const R).mono' ((continuous_clip R).comp hf).measurable.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs, Function.comp_apply] using abs_clip_le hR.le (f x))
  rw [← integral_sub hfi hci, ← integral_div]
  calc
    |∫ x, f x - clip R (f x) ∂μ| ≤ ∫ x, |f x - clip R (f x)| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - clip R (f x))
    _ ≤ ∫ x, f x ^ 2 / R ∂μ :=
      integral_mono ((hfi.sub hci).abs) (hsq.div_const R) (fun x => abs_clip_error_le_sq_div hR (f x))

theorem integral_tendsto_of_weak_bdd_sq
    {P : ℕ → ProbabilityMeasure X} {p : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 p)) {f : X → ℝ} (hf : Continuous f)
    (hsq : ∀ n, Integrable (fun x => f x ^ 2) (P n : Measure X))
    (hsqp : Integrable (fun x => f x ^ 2) (p : Measure X))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, f x ^ 2 ∂(P n : Measure X)) ≤ C)
    (hboundp : (∫ x, f x ^ 2 ∂(p : Measure X)) ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂(P n : Measure X)) atTop (𝓝 (∫ x, f x ∂(p : Measure X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := 1 + 4*C/ε
  have hR : 0 < R := by unfold R; positivity
  have hSmall : C/R < ε/4 := by
    apply (div_lt_iff₀ hR).mpr
    unfold R
    field_simp
    linarith
  let g := clipBC f hf R hR.le
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) g
  have hg' : Tendsto (fun n => ∫ x, clip R (f x) ∂(P n : Measure X)) atTop
      (𝓝 (∫ x, clip R (f x) ∂(p : Measure X))) := hg
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hg') (ε/2) (by positivity))
  refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
  have h1 := (integral_clip_error hf (hsq n) hR).trans (div_le_div_of_nonneg_right (hbound n) hR.le)
  have h3 := (integral_clip_error hf hsqp hR).trans (div_le_div_of_nonneg_right hboundp hR.le)
  have h2 := hN n hn
  rw [Real.dist_eq] at h2 ⊢
  calc
    _ ≤ |(∫ x, f x ∂(P n : Measure X)) - (∫ x, clip R (f x) ∂(P n : Measure X))|
      + |(∫ x, clip R (f x) ∂(P n : Measure X)) - (∫ x, clip R (f x) ∂(p : Measure X))|
      + |(∫ x, clip R (f x) ∂(p : Measure X)) - (∫ x, f x ∂(p : Measure X))| := by
      apply (abs_sub_le _ _ _).trans
      gcongr
      exact abs_sub_le _ _ _
    _ < ε := by
      rw [abs_sub_comm (∫ x, clip R (f x) ∂(p : Measure X)) _]
      linarith

#print axioms integral_tendsto_of_weak_bdd_sq

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem integrable_id_of_norm_sq {μ : Measure E} [IsFiniteMeasure μ]
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) : Integrable (fun x : E => x) μ := by
  apply (h₂.add (integrable_const (1:ℝ))).mono' measurable_id.aestronglyMeasurable
  filter_upwards [] with x
  change ‖x‖ ≤ ‖x‖^2+1
  nlinarith [sq_nonneg (‖x‖ - 1)]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem inner_sq_le (a x : E) : ⟪a,x⟫^2 ≤ ‖a‖^2 * ‖x‖^2 := by
  have h := abs_real_inner_le_norm a x
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
  rwa [sq_abs, mul_pow] at hsq

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem integrable_inner_sq {μ : Measure E} (a : E)
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    Integrable (fun x : E => ⟪a,x⟫^2) μ := by
  apply (h₂.const_mul (‖a‖^2)).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact inner_sq_le _ _

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem integral_inner_sq_le {μ : Measure E} (a : E)
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    (∫ x, ⟪a,x⟫^2 ∂μ) ≤ ‖a‖^2 * (∫ x, ‖x‖^2 ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_inner_sq _ h₂) (h₂.const_mul _) (inner_sq_le a)

theorem centered_of_weak_bdd_norm_sq
    {P : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 p))
    (h₂ : ∀ n, Integrable (fun x : E => ‖x‖^2) (P n : Measure E))
    (h₂p : Integrable (fun x : E => ‖x‖^2) (p : Measure E))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ x : E, ‖x‖^2 ∂(P n : Measure E)) ≤ C)
    (hboundp : (∫ x : E, ‖x‖^2 ∂(p : Measure E)) ≤ C)
    (hcenter : ∀ n, (∫ x : E, x ∂(P n : Measure E)) = 0) :
    (∫ x : E, x ∂(p : Measure E)) = 0 := by
  let a := ∫ x : E, x ∂(p : Measure E)
  let L := innerSL ℝ a
  have hlim := integral_tendsto_of_weak_bdd_sq hP L.continuous
    (fun n => integrable_inner_sq a (h₂ n)) (integrable_inner_sq a h₂p)
    (‖a‖^2*C) (by positivity)
    (fun n => (integral_inner_sq_le a (h₂ n)).trans
      (mul_le_mul_of_nonneg_left (hbound n) (sq_nonneg _)))
    ((integral_inner_sq_le a h₂p).trans
      (mul_le_mul_of_nonneg_left hboundp (sq_nonneg _)))
  have hz (n : ℕ) : (∫ x : E, L x ∂(P n : Measure E)) = 0 := by
    rw [L.integral_comp_comm (integrable_id_of_norm_sq (h₂ n)), hcenter n, map_zero]
  simp_rw [hz] at hlim
  have he : (∫ x : E, L x ∂(p : Measure E)) = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [L.integral_comp_comm (integrable_id_of_norm_sq h₂p)] at he
  change ⟪a,a⟫ = 0 at he
  exact inner_self_eq_zero.mp he
end Hilbert

#print axioms centered_of_weak_bdd_norm_sq
end GlobalVarianceStability
