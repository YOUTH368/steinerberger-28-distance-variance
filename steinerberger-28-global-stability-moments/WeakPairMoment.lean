import WeakFirstMoment
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
noncomputable section
namespace GlobalVarianceStability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem center_map_eq_zero_of_centered {μ : Measure E} [IsProbabilityMeasure μ]
    {q : E} (h₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hcenter : (∫ x : E, x ∂μ) = 0)
    (hmap : (∫ x : E, x ∂(μ.map (fun x => x + -q))) = 0) : q = 0 := by
  let e := MeasurableEquiv.addRight (-q)
  change (∫ x : E, x ∂(μ.map e)) = 0 at hmap
  rw [e.measurableEmbedding.integral_map] at hmap
  change (∫ x : E, x + -q ∂μ) = 0 at hmap
  rw [integral_add (integrable_id_of_norm_sq h₂) (integrable_const _), hcenter,
    integral_const] at hmap
  simpa using hmap

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pair_dist_sq_le (z : E × E) :
    dist z.1 z.2 ^ 2 ≤ 2*‖z.1‖^2 + 2*‖z.2‖^2 := by
  rw [dist_eq_norm]
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sub_le z.1 z.2)
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem integrable_pair_dist_sq {μ : Measure E} [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    Integrable (fun z : E × E => dist z.1 z.2 ^ 2) (μ.prod μ) := by
  have h := ((h₂.comp_fst μ).const_mul 2).add ((h₂.comp_snd μ).const_mul 2)
  apply h.mono' (by fun_prop)
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pair_dist_sq_le z

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem integral_pair_dist_sq_le {μ : Measure E} [IsProbabilityMeasure μ]
    (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    (∫ z : E × E, dist z.1 z.2 ^ 2 ∂(μ.prod μ)) ≤ 4*(∫ x : E, ‖x‖^2 ∂μ) := by
  have h₁ := (h₂.comp_fst μ).const_mul 2
  have h₂' := (h₂.comp_snd μ).const_mul 2
  have h := integral_mono (integrable_pair_dist_sq h₂) (h₁.add h₂') pair_dist_sq_le
  change (∫ z : E × E, dist z.1 z.2 ^ 2 ∂(μ.prod μ)) ≤
    ∫ z : E × E, 2*‖z.1‖^2 + 2*‖z.2‖^2 ∂(μ.prod μ) at h
  rw [integral_add h₁ h₂', integral_const_mul, integral_const_mul,
    integral_fun_fst (μ:=μ) (ν:=μ) (fun x : E => ‖x‖^2),
    integral_fun_snd (μ:=μ) (ν:=μ) (fun x : E => ‖x‖^2)] at h
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith only [h]


omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem pair_mean_tendsto_of_weak_bdd_norm_sq
    {P : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 p))
    (h₂ : ∀ n, Integrable (fun x : E => ‖x‖^2) (P n : Measure E))
    (h₂p : Integrable (fun x : E => ‖x‖^2) (p : Measure E))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ x : E, ‖x‖^2 ∂(P n : Measure E)) ≤ C)
    (hboundp : (∫ x : E, ‖x‖^2 ∂(p : Measure E)) ≤ C) :
    Tendsto (fun n => ∫ z : E × E, dist z.1 z.2 ∂((P n : Measure E).prod (P n : Measure E)))
      atTop (𝓝 (∫ z : E × E, dist z.1 z.2 ∂((p : Measure E).prod (p : Measure E)))) := by
  have hp : Tendsto (fun n => (P n).prod (P n)) atTop (𝓝 (p.prod p)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hP)
  exact integral_tendsto_of_weak_bdd_sq hp (by fun_prop)
    (fun n => integrable_pair_dist_sq (h₂ n)) (integrable_pair_dist_sq h₂p)
    (4*C) (by positivity)
    (fun n => (integral_pair_dist_sq_le (h₂ n)).trans (by linarith [hbound n]))
    ((integral_pair_dist_sq_le h₂p).trans (by linarith))

/-- Generic exact cost/second moment bridge, suitable for centered pair variance
once the identity cost = 2 * second moment - pair mean² is established. -/
theorem second_moment_tendsto_of_cost_mean
    {M V A : ℕ → ℝ} {m v a : ℝ}
    (hM : Tendsto M atTop (𝓝 m)) (hV : Tendsto V atTop (𝓝 v))
    (hId : ∀ n, V n = 2*A n - (M n)^2) (hl : v = 2*a - m^2) :
    Tendsto A atTop (𝓝 a) := by
  have h := (hV.add (hM.pow 2)).div_const 2
  have he (n : ℕ) : (V n + M n^2)/2 = A n := by rw [hId]; ring
  have hle : (v+m^2)/2 = a := by rw [hl]; ring
  simpa only [he,hle] using h

#print axioms center_map_eq_zero_of_centered
#print axioms pair_mean_tendsto_of_weak_bdd_norm_sq
#print axioms second_moment_tendsto_of_cost_mean
end GlobalVarianceStability
