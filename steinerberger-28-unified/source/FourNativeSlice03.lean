import FourNativeSlice02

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

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped BigOperators
namespace DistanceVarianceCoercive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dist_affine_scale (x y c : E) (r : ℝ) (hr : 0 < r) :
    dist y (x + r • c) = r * dist (r⁻¹ • (y-x)) c := by
  have hEq : y = x + r • (r⁻¹ • (y-x)) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  conv_lhs => rw [hEq]
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]

private theorem scaled_cover (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4)) (x : E)
    (r : ℝ) (hr : 0 < r) :
    closedBall x (2*r) ⊆ ⋃ c ∈ T, ball (x + r • c) (r/4) := by
  intro y hy
  have hy' : ‖y-x‖ ≤ 2*r := by
    rwa [mem_closedBall, dist_eq_norm] at hy
  have H : (r⁻¹ • (y-x)) ∈ closedBall (0:E) 2 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹*(2*r) := mul_le_mul_of_nonneg_left hy' (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp
  obtain ⟨c,hcT,hc⟩ := mem_iUnion₂.mp (hT H)
  apply mem_iUnion₂.mpr
  refine ⟨c,hcT,?_⟩
  rw [mem_ball, dist_affine_scale x y c r hr]
  rw [mem_ball] at hc
  exact (mul_lt_mul_of_pos_left hc hr).trans_le (by norm_num [div_eq_mul_inv, mul_comm])

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem some_ball_large (μ : Measure E) [IsProbabilityMeasure μ]
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ) (hpos : 0 < m) :
    ∃ x : E, 1/4 ≤ μ.real (closedBall x (2*m)) := by
  by_contra! H
  have hpoint : ∀ᵐ x ∂μ, 3*m/2 ≤ ∫ y : E, dist x y ∂μ := by
    filter_upwards [hD.prod_right_ae] with x hx
    let S : Set E := (closedBall x (2*m))ᶜ
    have hS : MeasurableSet S := measurableSet_closedBall.compl
    have hV : 3/4 ≤ μ.real S := by
      rw [show μ.real S = 1-μ.real (closedBall x (2*m)) by
        rw [show S = (closedBall x (2*m))ᶜ from rfl, measureReal_compl measurableSet_closedBall]
        simp [Measure.real]]
      linarith [H x]
    have hcmp : ∀ y : E, S.indicator (fun _ : E ↦ 2*m) y ≤ dist x y := by
      intro y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        have U : 2*m < dist y x := lt_of_not_ge hy
        rw [dist_comm]
        exact U.le
      · rw [indicator_of_notMem hy]
        positivity
    calc
      _ ≤ μ.real S * (2*m) := by nlinarith
      _ = ∫ y : E, S.indicator (fun _ : E ↦ 2*m) y ∂μ := by
        rw [MeasureTheory.integral_indicator hS, setIntegral_const, smul_eq_mul]
      _ ≤ _ := integral_mono ((integrable_const _).indicator hS) hx hcmp
  have hc : (3*m/2) ≤ ∫ x : E, ∫ y : E, dist x y ∂μ ∂μ := by
    simpa [Measure.real] using
      integral_mono_ae (integrable_const (3*m/2)) hD.integral_prod_left hpoint
  rw [← integral_prod _ hD, ← hm] at hc
  linarith

omit [BorelSpace E] in
private theorem large_cell (μ : Measure E) [IsProbabilityMeasure μ] (T : Finset E)
    (hT : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4))
    (x : E) (m : ℝ) (hpos : 0 < m)
    (hx : 1/4 ≤ μ.real (closedBall x (2*m))) :
    ∃ c : E, 1/(4*(T.card+1):ℝ) ≤ μ.real (ball c (m/4)) := by
  by_contra! H
  have hcover := scaled_cover T hT x m hpos
  have hμ : μ.real (closedBall x (2*m)) ≤
      ∑ c ∈ T, μ.real (ball (x + m • c) (m/4)) :=
    (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
  have hu : (∑ c ∈ T, μ.real (ball (x + m • c) (m/4))) ≤
      ∑ _c ∈ T, (1/(4*(T.card+1):ℝ)) :=
    Finset.sum_le_sum (fun c _ ↦ (H (x + m • c)).le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hu
  have Z := (hx.trans (hμ.trans hu))
  have Z' : (1:ℝ)/4 ≤ (T.card:ℝ)/(4*(T.card+1)) := by
    simpa only [one_div, div_eq_mul_inv, one_mul] using Z
  have R := (le_div_iff₀ (by positivity : (0:ℝ) < 4*(T.card+1))).mp Z'
  linarith

/-- Any normed space with a compact radius-two ball has a uniform positive
variance-to-mean-squared constant for pairwise distances under probability laws. -/
theorem uniform_distance_variance (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) →
      κ*m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ := by
  classical
  obtain ⟨S,_,hS,hCov⟩ := hcompact.finite_cover_balls (show (0:ℝ) < 1/4 by norm_num)
  let T := hS.toFinset
  have hTCov : closedBall (0:E) 2 ⊆ ⋃ c ∈ T, ball c (1/4) := by
    simpa [T] using hCov
  let b : ℝ := 1/(4*(T.card+1):ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^2/4,by positivity,?_⟩
  intro μ _ m hD hV
  have hm₀ : 0 ≤ m := integral_nonneg (fun _ ↦ dist_nonneg)
  rcases eq_or_lt_of_le hm₀ with he | hp
  · simp only [← he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  obtain ⟨x,hx⟩ := some_ball_large μ hD m rfl hp
  obtain ⟨c,hc⟩ := large_cell μ T hTCov x m hp hx
  let A := ball c (m/4)
  have hMeas : MeasurableSet (A ×ˢ A) := measurableSet_ball.prod measurableSet_ball
  have hDt : ∀ p : E × E, (A ×ˢ A).indicator (fun _ ↦ m^2/4) p ≤
      (dist p.1 p.2-m)^2 := by
    intro p
    by_cases h : p ∈ A ×ˢ A
    · rw [indicator_of_mem h]
      have h₁ : dist p.1 c < m/4 := h.1
      have h₂ : dist p.2 c < m/4 := h.2
      have hdist := dist_triangle_right p.1 p.2 c
      nlinarith [sq_nonneg (dist p.1 p.2-m), mul_nonneg (show 0 ≤ m/2-dist p.1 p.2 by linarith)
        (show 0 ≤ 3*m/2-dist p.1 p.2 by linarith)]
    · rw [indicator_of_notMem h]
      positivity
  have hcmp := integral_mono ((integrable_const (m^2/4)).indicator hMeas) hV hDt
  rw [MeasureTheory.integral_indicator hMeas, setIntegral_const, smul_eq_mul, measureReal_prod_prod] at hcmp
  have hh : b ≤ μ.real A := hc
  have hs : b^2 ≤ (μ.real A)^2 := pow_le_pow_left₀ hb.le hh 2
  calc
    b^2/4*m^2 = b^2*(m^2/4) := by ring
    _ ≤ (μ.real A)^2*(m^2/4) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by simpa only [pow_two] using hcmp

omit [NormedSpace ℝ E] [BorelSpace E] in
private theorem variance_dist_eq_second_sub (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℝ) (hm : m = ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ)
    (hD : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ))
    (hD2 : Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ)) :
    (∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ) =
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ)-m^2 := by
  have he : ∀ p : E × E, (dist p.1 p.2-m)^2 =
      (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 := by intro p; ring
  have hInt := hD2.sub (hD.const_mul (2*m))
  have HH := integral_add hInt (integrable_const (m^2))
  simp only [Pi.sub_apply] at HH
  simp_rw [he]
  rw [HH, integral_sub hD2 (hD.const_mul (2*m)),
    MeasureTheory.integral_const_mul, ← hm]
  simp [Measure.real]
  ring

/-- Uniform control of the raw second moment of pairwise distance by its variance. -/
theorem distance_variance_controls_second (hcompact : IsCompact (closedBall (0:E) 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      let m := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
      Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) →
      Integrable (fun p : E × E ↦ (dist p.1 p.2)^2) (μ.prod μ) →
      (∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) ≤
        C * ((∫ p : E × E, (dist p.1 p.2)^2 ∂μ.prod μ) - m^2) := by
  obtain ⟨κ,hκ,h⟩ := uniform_distance_variance hcompact
  refine ⟨1+κ⁻¹,by positivity,?_⟩
  intro μ _ m hD hD2
  have hInt : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) := by
    have HI := (hD2.sub (hD.const_mul (2*m))).add (integrable_const (m^2))
    apply HI.congr
    filter_upwards [] with p
    change (dist p.1 p.2)^2 - (2*m)*dist p.1 p.2 + m^2 = (dist p.1 p.2-m)^2
    ring
  have H := h μ hD hInt
  change κ*m^2 ≤ _ at H
  rw [variance_dist_eq_second_sub μ m rfl hD hD2] at H
  have K := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hκ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at K
  linarith

end DistanceVarianceCoercive
#print axioms DistanceVarianceCoercive.distance_variance_controls_second
#print axioms DistanceVarianceCoercive.uniform_distance_variance

/- SPDX-License-Identifier: MIT -/

open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace DistanceVarianceTight

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform second moment bounds imply weak relative compactness of probability laws. -/
theorem compact_closure_of_uniform_second (S : Set (ProbabilityMeasure E)) (B : ℝ≥0)
    (hB : ∀ μ ∈ S, (∫⁻ x : E, ENNReal.ofReal (‖x‖^2) ∂(μ : Measure E)) ≤ (B:ℝ≥0∞)) :
    IsCompact (closure S) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · subst ε
    exact ⟨∅,isCompact_empty,fun _ _ ↦ le_top⟩
  have hepos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let R := Real.sqrt ((B:ℝ)/ε.toReal)+1
  have hp : 0 < R := by dsimp [R]; positivity
  refine ⟨closedBall (0:E) R,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hF : Measurable (fun x : E ↦ ENNReal.ofReal (‖x‖^2)) := by fun_prop
  have H := meas_ge_le_lintegral_div (μ := (μ : Measure E)) hF.aemeasurable
    (show ENNReal.ofReal (R^2) ≠ 0 by positivity)
    (show ENNReal.ofReal (R^2) ≠ ∞ by finiteness)
  have hsub : (closedBall (0:E) R)ᶜ ⊆ {x : E | ENNReal.ofReal (R^2) ≤ ENNReal.ofReal (‖x‖^2)} := by
    intro x hx
    have hdist : R < ‖x‖ := by
      have J : ¬ dist x 0 ≤ R := hx
      simpa using lt_of_not_ge J
    simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp.le hdist.le 2)
  calc
    _ ≤ _ := (measure_mono hsub).trans H
    _ ≤ (B:ℝ≥0∞) / ENNReal.ofReal (R^2) := ENNReal.div_le_div_right (hB μ hμ) _
    _ ≤ ε := by
      apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp))) (by finiteness)).2
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hepos.le]
      have haux : (B:ℝ)/ε.toReal ≤ R^2 := by
        dsimp [R]
        have hb : 0 ≤ (B:ℝ)/ε.toReal := by positivity
        have heq := Real.sq_sqrt hb
        nlinarith [Real.sqrt_nonneg ((B:ℝ)/ε.toReal)]
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal ((div_le_iff₀ hepos).mp haux |>.trans_eq (mul_comm _ _))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.compact_closure_of_uniform_second

open Filter
open scoped Topology
namespace DistanceVarianceTight

/-- Weak limits preserve domination by a fixed outer-regular measure. -/
theorem measure_cap_of_weak_limit {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    (cap : Measure X) [Measure.OuterRegular cap]
    (L : Filter ι) [L.NeBot] (P : ι → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (hμ : Tendsto P L (𝓝 μ))
    (hcap : ∀ᶠ i in L, (P i : Measure X) ≤ cap) : (μ : Measure X) ≤ cap := by
  apply Measure.le_iff'.mpr
  intro A
  by_contra! hd
  obtain ⟨U,hAU,hU,hlt⟩ := A.exists_isOpen_lt_of_lt _ hd
  have hL : (L.liminf fun i ↦ (P i : Measure X) U) ≤ cap U := by
    simpa using (liminf_le_liminf (hcap.mono fun _ hi ↦ hi U))
  exact (not_le_of_gt hlt)
    ((measure_mono hAU).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU).trans hL))

end DistanceVarianceTight
#print axioms DistanceVarianceTight.measure_cap_of_weak_limit


open Filter
open scoped Topology
namespace DistanceVarianceTight

section Compact
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [CompactSpace X] in
theorem isClosed_measure_cap (cap : Measure X) [Measure.OuterRegular cap] :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) ≤ cap} := by
  let S : Set (ProbabilityMeasure X) := {μ | (μ : Measure X) ≤ cap}
  change IsClosed S
  apply isClosed_of_closure_subset
  intro μ hμ
  let : (𝓝[S] μ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hμ
  have ht : Tendsto (id : ProbabilityMeasure X → ProbabilityMeasure X) (𝓝[S] μ) (𝓝 μ) := nhdsWithin_le_nhds
  exact measure_cap_of_weak_limit cap (𝓝[S] μ) id μ ht self_mem_nhdsWithin

noncomputable def compactKernelVariance (f : C(X × X, ℝ))
    (μ : ProbabilityMeasure X) : ℝ :=
  (∫ p, (f p)^2 ∂((μ.prod μ) : Measure (X × X))) -
      (∫ p, f p ∂((μ.prod μ) : Measure (X × X)))^2

theorem continuous_compactKernelVariance (f : C(X × X, ℝ)) :
    Continuous (compactKernelVariance f) := by
  have hprod : Continuous (fun μ : ProbabilityMeasure X ↦ μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  let fsq : C(X × X, ℝ) := ⟨fun x ↦ (f x)^2, f.continuous.pow 2⟩
  have hi := (ProbabilityMeasure.continuous_integral_continuousMap f).comp hprod
  have hsq := (ProbabilityMeasure.continuous_integral_continuousMap fsq).comp hprod
  exact hsq.sub (hi.pow 2)

theorem exists_compact_capped_variance_min
    (cap : Measure X) [Measure.OuterRegular cap] (f : C(X × X, ℝ))
    (h : ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) ≤ cap ∧
      ∀ ν : ProbabilityMeasure X, (ν : Measure X) ≤ cap →
        compactKernelVariance f μ ≤ compactKernelVariance f ν := by
  obtain ⟨μ,hμ,hmin⟩ := (isClosed_measure_cap cap).isCompact.exists_isMinOn
    h (continuous_compactKernelVariance f).continuousOn
  exact ⟨μ,hμ,fun ν hν ↦ hmin hν⟩

end Compact
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_compact_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def pairDistVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(μ.prod μ)) -
    (∫ p : E × E, dist p.1 p.2 ∂(μ.prod μ)) ^ 2

theorem exists_supported_capped_variance_min (K : Set E) (hK : IsCompact K)
    (cap : Measure E)
    [Measure.OuterRegular (cap.comap (Subtype.val : K → E))]
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet
  have hKf : range f = K := Subtype.range_coe
  let k : C(K × K, ℝ) :=
    ⟨fun p ↦ dist (f p.1) (f p.2), (continuous_subtype_val.comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)⟩
  let push (μ : ProbabilityMeasure K) : ProbabilityMeasure E :=
    μ.map hf.measurable.aemeasurable
  let pull (ν : ProbabilityMeasure E) (hv : (ν : Measure E) Kᶜ = 0) : ProbabilityMeasure K :=
    ⟨(ν : Measure E).comap f, ⟨by
      rw [hf.comap_apply, image_univ, hKf]
      have hv' : ∀ᵐ x ∂(ν : Measure E), x ∈ K := by rw [ae_iff]; exact hv
      rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hv', measure_univ]⟩⟩
  have pull_le {ν : ProbabilityMeasure E} (hν : (ν : Measure E) ≤ cap)
      (hs : (ν : Measure E) Kᶜ = 0) :
      (pull ν hs : Measure K) ≤ cap.comap f := by
    apply Measure.le_iff'.mpr
    intro A
    change (ν : Measure E).comap f A ≤ cap.comap f A
    simp only [hf.comap_apply]
    exact hν _
  have push_pull (ν : ProbabilityMeasure E) (hs : (ν : Measure E) Kᶜ = 0) :
      (push (pull ν hs) : Measure E) = (ν : Measure E) := by
    change ((ν : Measure E).comap f).map f = (ν : Measure E)
    rw [hf.map_comap, hKf]
    exact Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hs)
  have cost (μ : ProbabilityMeasure K) :
      pairDistVariance (push μ : Measure E) = compactKernelVariance k μ := by
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure K).map f).prod
      ((μ : Measure K).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    rfl
  obtain ⟨ν,hν,hs⟩ := h
  obtain ⟨μ,hμ,hmin⟩ := exists_compact_capped_variance_min (cap.comap f) k
    ⟨pull ν hs, pull_le hν hs⟩
  refine ⟨push μ, ?_, ?_, ?_⟩
  · change (μ : Measure K).map f ≤ cap
    exact ((Measure.map_mono hμ hf.measurable).trans (by
      rw [hf.map_comap]
      exact Measure.restrict_le_self))
  · change (μ : Measure K).map f Kᶜ = 0
    rw [hf.map_apply]
    have hh : f ⁻¹' Kᶜ = ∅ := by
      ext x
      simp [f]
    rw [hh, measure_empty]
  · intro ρ hρ hρs
    rw [cost, ← push_pull ρ hρs, cost]
    exact hmin _ (pull_le hρ hρs)
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_supported_capped_variance_min_of_finite (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (h : ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → (ν : Measure E) Kᶜ = 0 →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  let : IsFiniteMeasure (cap.comap (Subtype.val : K → E)) := ⟨by
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_univ, Subtype.range_coe]
    exact hc⟩
  exact exists_supported_capped_variance_min K hK cap h
end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_supported_capped_variance_min_of_finite

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,?_⟩
  intro ν hν
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_replacement

namespace DistanceVarianceTight
section Supported
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- It suffices to replace competitors no worse than the reference law by
capped laws of compact support with no increase in variance. -/
theorem exists_global_capped_variance_min_of_good_replacement (K : Set E) (hK : IsCompact K)
    (cap : Measure E) (hc : cap K < ∞)
    (Good : ProbabilityMeasure E → Prop)
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ cap)
    (hrefs : (ref : Measure E) Kᶜ = 0)
    (hgood : ∀ μ : ProbabilityMeasure E, (μ : Measure E) Kᶜ = 0 → Good μ)
    (hreplace : ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
      pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E) →
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        pairDistVariance (σ : Measure E) ≤ pairDistVariance (ν : Measure E)) :
    ∃ μ : ProbabilityMeasure E, (μ : Measure E) ≤ cap ∧ (μ : Measure E) Kᶜ = 0 ∧ Good μ ∧
      ∀ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap → Good ν →
        pairDistVariance (μ : Measure E) ≤ pairDistVariance (ν : Measure E) := by
  obtain ⟨μ,hμ,hμs,hmin⟩ := exists_supported_capped_variance_min_of_finite K hK cap hc
    ⟨ref,href,hrefs⟩
  refine ⟨μ,hμ,hμs,hgood μ hμs,?_⟩
  intro ν hν hνg
  by_cases hle : pairDistVariance (ν : Measure E) ≤ pairDistVariance (ref : Measure E)
  · obtain ⟨σ,hσ,hσs,hvar⟩ := hreplace ν hν hνg hle
    exact (hmin σ hσ hσs).trans hvar
  · exact (hmin ref href hrefs).trans (le_of_lt (lt_of_not_ge hle))

end Supported
end DistanceVarianceTight
#print axioms DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement

namespace DistanceVarianceTight
section CompactMoments
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem secondMoment_of_compact_support {K : Set E} (hK : IsCompact K)
    (μ : ProbabilityMeasure E) (hs : (μ : Measure E) Kᶜ = 0) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ : Measure E) := by
  let := μ.prop
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hμ : ∀ᵐ x ∂(μ : Measure E), x ∈ K := by rw [ae_iff]; exact hs
  apply (integrable_const ((max 0 R) ^ 2) : Integrable (fun _ : E ↦ (max 0 R) ^ 2)
    (μ : Measure E)).mono' (by fun_prop)
  filter_upwards [hμ] with x hx
  have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg x, le_max_right 0 R]
end CompactMoments
end DistanceVarianceTight
#print axioms DistanceVarianceTight.secondMoment_of_compact_support

namespace DistanceVarianceTight
section Center
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem recenter_capped_variance (cap : Measure E)
    (hinv : ∀ a : E, cap.map (fun x ↦ x + a) = cap)
    (μ : ProbabilityMeasure E) (hcap : (μ : Measure E) ≤ cap)
    (h₂ : Integrable (fun x : E ↦ ‖x‖^2) (μ : Measure E)) :
    ∃ ν : ProbabilityMeasure E, (ν : Measure E) ≤ cap ∧
      Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E) ∧
      (∫ x : E, x ∂(ν : Measure E)) = 0 ∧
      pairDistVariance (ν : Measure E) = pairDistVariance (μ : Measure E) := by
  let m : E := ∫ x : E, x ∂(μ : Measure E)
  let e := MeasurableEquiv.addRight (-m)
  let f : E → E := e
  have hf : MeasurableEmbedding f := e.measurableEmbedding
  let ν : ProbabilityMeasure E := μ.map hf.measurable.aemeasurable
  let := μ.prop
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · change (μ : Measure E).map f ≤ cap
    exact (Measure.map_mono hcap hf.measurable).trans_eq (hinv (-m))
  · change Integrable (fun x : E ↦ ‖x‖^2) ((μ : Measure E).map f)
    rw [hf.integrable_map_iff]
    have hm : Integrable (fun x : E ↦ 2 * ‖x‖ ^ 2 + 2 * ‖m‖ ^ 2) (μ : Measure E) :=
      (h₂.const_mul 2).add (integrable_const _)
    have hg : Measurable (fun x : E ↦ ‖x‖ ^ 2) := by fun_prop
    apply hm.mono' (hg.comp hf.measurable).aestronglyMeasurable
    filter_upwards [] with x
    change ‖‖x + -m‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x + -m‖ ≤ ‖x‖ + ‖m‖ := by simpa using norm_add_le x (-m)
    nlinarith [norm_nonneg (x + -m), norm_nonneg x, norm_nonneg m, sq_nonneg (‖x‖ - ‖m‖)]
  · change (∫ x : E, x ∂((μ : Measure E).map f)) = 0
    rw [hf.integral_map]
    have hx : Integrable (fun x : E ↦ x) (μ : Measure E) := by
      refine (integrable_norm_iff (measurable_id.aestronglyMeasurable : AEStronglyMeasurable
        (fun x : E ↦ x) (μ : Measure E))).mp ?_
      apply (h₂.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
      filter_upwards [] with x
      change ‖‖x‖‖ ≤ ‖x‖ ^ 2 + 1
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    change (∫ x : E, x + -m ∂(μ : Measure E)) = 0
    rw [integral_add hx (integrable_const _), MeasureTheory.integral_const]
    simp [m]
  · unfold pairDistVariance
    change (∫ p : E × E, dist p.1 p.2 ^ 2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) -
      (∫ p : E × E, dist p.1 p.2 ∂(((μ : Measure E).map f).prod
      ((μ : Measure E).map f))) ^ 2 = _
    rw [Measure.map_prod_map _ _ hf.measurable hf.measurable]
    rw [(hf.prodMap hf).integral_map, (hf.prodMap hf).integral_map]
    change (∫ p : E × E, dist (p.1 + -m) (p.2 + -m)^2 ∂((μ : Measure E).prod μ)) -
      (∫ p : E × E, dist (p.1 + -m) (p.2 + -m) ∂((μ : Measure E).prod μ))^2 = _
    simp [dist_eq_norm]
end Center
end DistanceVarianceTight
#print axioms DistanceVarianceTight.recenter_capped_variance

end NativeLow
