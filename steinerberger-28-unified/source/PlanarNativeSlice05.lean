import PlanarNativeSlice04

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set

namespace DistanceVarianceGini

noncomputable def ranks : Measure ℝ := volume.restrict (Ioc 0 1)

theorem kernel_sq :
    (∫ u : ℝ, (2*u-1)^2 ∂ranks) = 1/3 := by
  change (∫ u : ℝ in Ioc 0 1, (2*u-1)^2) = 1/3
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ = ∫ u : ℝ in 0..1, 4 * u^2 - 4*u + 1 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_sub ((show Continuous _ by fun_prop).intervalIntegrable _ _) ((show Continuous _ by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
      norm_num

theorem gini_rank_kernel (q : ℝ → ℝ) (m : ℝ)
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    2 * (∫ u : ℝ, (2*u-1) * (q u-m) ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hk : MemLp (fun u : ℝ ↦ 2*u-1) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have H := integral_mul_norm_le_Lp_mul_Lq
    (show Real.HolderConjugate (2:ℝ) 2 by exact Real.HolderConjugate.two_two)
    (by simpa using hk) (by simpa using hq)
  have H' : (∫ u : ℝ, ‖2*u-1‖ * ‖q u-m‖ ∂ranks) ≤
      Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
    calc
      _ ≤ _ := H
      _ = _ := by
        simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [kernel_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/3)]
        congr 1
        ring
  have hI : Integrable (fun u : ℝ ↦ ‖2*u-1‖ * ‖q u-m‖) ranks := by
    exact hk.norm.integrable_mul hq.norm
  apply mul_le_mul_of_nonneg_left (_ : _ ≤ _) (by norm_num)
  exact (integral_mono_ae (hk.integrable_mul hq) hI (by
      filter_upwards [] with u
      change (2*u-1) * (q u-m) ≤ _
      exact le_trans (le_abs_self _) (by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))).trans H'

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_kernel
open MeasureTheory Set
namespace DistanceVarianceGini

noncomputable def rankPart (q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Iic x).indicator (fun _ ↦ q x) y - (Ici x).indicator (fun _ ↦ q x) y

instance : IsFiniteMeasure ranks := by
  constructor
  simp [ranks, Real.volume_Ioc]

theorem rankPart_inner (q : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ v, rankPart q u v ∂ranks) = (2*u-1) * q u := by
  unfold rankPart
  have Hlo : Iic u ∩ Ioc (0:ℝ) 1 = Ioc 0 u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor <;> intro h
    · exact ⟨h.2.1,h.1⟩
    · exact ⟨h.2,h.1,h.2.trans hu.2⟩
  have Hhi : Ici u ∩ Ioc (0:ℝ) 1 = Icc u 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
    constructor <;> intro h
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨h.1,hu.1.trans_le h.1,h.2⟩
  rw [integral_sub ((integrable_const _).indicator measurableSet_Iic)
     ((integrable_const _).indicator measurableSet_Ici),
     integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ici,
     integral_const, integral_const]
  simp only [ranks, Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Ici, Hlo, Hhi, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Icc,
    ENNReal.toReal_ofReal (le_of_lt hu.1), ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2),
    sub_zero, smul_eq_mul]
  ring

theorem rankPart_integrable {q : ℝ → ℝ} (hq : Integrable q ranks) :
    Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.1 xy.2) (ranks.prod ranks) := by
  have h₁ : MeasurableSet {xy : ℝ × ℝ | xy.2 ≤ xy.1} :=
    measurableSet_le measurable_snd measurable_fst
  have h₂ : MeasurableSet {xy : ℝ × ℝ | xy.1 ≤ xy.2} :=
    measurableSet_le measurable_fst measurable_snd
  exact (((hq.comp_fst ranks).indicator h₁).sub ((hq.comp_fst ranks).indicator h₂))

theorem gini_rank_identity {q : ℝ → ℝ} (hq : Integrable q ranks)
    (hm : MonotoneOn q (Ioo (0:ℝ) 1)) :
    (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
        2 * (∫ u, (2*u-1)*q u ∂ranks) := by
  have hp := rankPart_integrable hq
  have hp₂ : Integrable (fun xy : ℝ × ℝ ↦ rankPart q xy.2 xy.1) (ranks.prod ranks) :=
    hp.swap
  have ha : ∀ᵐ x ∂ranks, x ∈ Ioo (0:ℝ) 1 := by
    rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hh : (∫ u, ∫ v, |q u-q v| ∂ranks ∂ranks) =
      ∫ u, ∫ v, (rankPart q u v + rankPart q v u) ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ha] with u hu
    apply integral_congr_ae
    filter_upwards [ha] with v hv
    rcases lt_trichotomy u v with huv | rfl | huv
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm hu hv huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv]
      ring
    · simp [rankPart]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm hv hu huv.le))]
      simp [rankPart, Set.indicator, huv.le, not_le.mpr huv, sub_eq_add_neg]
  rw [hh]
  have hF := integral_prod _ (hp.add hp₂)
  simp only [Pi.add_apply] at hF
  rw [← hF, integral_add hp hp₂, integral_prod _ hp, integral_prod_symm _ hp₂]
  have he : (∫ u, ∫ v, rankPart q u v ∂ranks ∂ranks) = ∫ u, (2*u-1)*q u ∂ranks := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rankPart_inner q hu
  rw [he]
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank_identity
namespace DistanceVarianceGini

/-- Sharp one-dimensional Gini bound for an increasing rank representation. -/
theorem gini_rank (q : ℝ → ℝ) (m : ℝ) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hq : MemLp (fun u ↦ q u - m) 2 ranks) :
    (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) ≤
      2 * Real.sqrt ((∫ u : ℝ, (q u-m)^2 ∂ranks) / 3) := by
  have hi : Integrable (fun u ↦ q u - m) ranks := hq.integrable (by norm_num)
  have hmono : MonotoneOn (fun u ↦ q u - m) (Ioo (0:ℝ) 1) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hm hx hy hxy) m
  have H := gini_rank_identity hi hmono
  have E : (∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |(q u-m)-(q v-m)| ∂ranks ∂ranks := by
    congr with u
    congr with v
    congr 1
    ring
  exact E.le.trans (H.le.trans (gini_rank_kernel q m hq))

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_rank
namespace DistanceVarianceGini

/-- The Gini bound for the pushforward of uniform ranks by a monotone quantile. -/
theorem gini_of_rank_pushforward (q : ℝ → ℝ) (μ : Measure ℝ) (m : ℝ)
    (hq : Measurable q) (hm : MonotoneOn q (Ioo (0:ℝ) 1))
    (hmap : Measure.map q ranks = μ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) := by
  subst μ
  have : IsFiniteMeasure (Measure.map q ranks) := Measure.isFiniteMeasure_map ranks q
  have hL' : MemLp (fun u ↦ q u - m) 2 ranks := hL.comp_of_map hq.aemeasurable
  have Houter : StronglyMeasurable (fun x : ℝ ↦
      ∫ y : ℝ, |x-y| ∂Measure.map q ranks) :=
    StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|) ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
  rw [integral_map hq.aemeasurable Houter.aestronglyMeasurable,
      integral_map hq.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ (x-m)^2)
        (Measure.map q ranks) by fun_prop)]
  have E : (∫ u : ℝ, ∫ y : ℝ, |q u-y| ∂Measure.map q ranks ∂ranks) =
      ∫ u : ℝ, ∫ v : ℝ, |q u-q v| ∂ranks ∂ranks := by
    apply integral_congr_ae
    filter_upwards [] with u
    exact integral_map hq.aemeasurable
      ((show Continuous (fun y : ℝ ↦ |q u-y|) by fun_prop).aestronglyMeasurable)
  exact E.le.trans (gini_rank q m hm hL')

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_of_rank_pushforward
open Filter ProbabilityTheory
open scoped Topology
namespace DistanceVarianceGini

noncomputable def rankQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

private theorem rank_tail_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ({x : ℝ | u ≤ cdf μ x} : Set ℝ).Nonempty := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)).exists
  exact ⟨x,(show u < cdf μ x from hx).le⟩

private theorem rank_tail_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    BddBelow {x : ℝ | u ≤ cdf μ x} := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)).exists
  refine ⟨x, fun y hy ↦ ?_⟩
  by_contra! h
  exact ((show cdf μ x < u from hx).not_ge (hy.trans ((monotone_cdf μ) h.le)))

theorem rankQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    rankQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  rw [rankQuantile, if_pos hu]
  constructor
  · intro h
    have hh : ∀ y ∈ Ioi x, u ≤ cdf μ y := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt (rank_tail_nonempty μ hu) (h.trans_lt hy)
      exact hz.trans ((monotone_cdf μ) hzy.le)
    have hc : ContinuousWithinAt (cdf μ) (Ioi x) x :=
      (cdf μ).right_continuous x |>.mono Ioi_subset_Ici_self
    exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall hh)
  · intro h
    exact csInf_le (rank_tail_bddBelow μ hu) h

theorem rankQuantile_mono (μ : Measure ℝ) :
    MonotoneOn (rankQuantile μ) (Ioo (0:ℝ) 1) := by
  intro u hu v hv huv
  apply (rankQuantile_le_iff μ hu _).2
  exact huv.trans ((rankQuantile_le_iff μ hv _).1 le_rfl)

private theorem rankQuantile_preimage (μ : Measure ℝ) (x : ℝ) :
    rankQuantile μ ⁻¹' Iic x =
      (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ (if 0 ≤ x then (Ioo 0 1)ᶜ else ∅) := by
  ext u
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · simp [hu, rankQuantile_le_iff μ hu x]
  · by_cases hx : 0 ≤ x <;> simp [rankQuantile, hu, hx]

theorem rankQuantile_measurable (μ : Measure ℝ) : Measurable (rankQuantile μ) := by
  refine measurable_of_Iic (fun x ↦ ?_)
  rw [rankQuantile_preimage μ x]
  apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic)
  split_ifs
  · exact measurableSet_Ioo.compl
  · exact MeasurableSet.empty

theorem rankQuantile_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (rankQuantile μ) ranks = μ := by
  rw [ranks, ← restrict_Ioo_eq_restrict_Ioc]
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by
    simp [Real.volume_Ioo]⟩
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (rankQuantile_measurable μ) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (rankQuantile_measurable μ)),
    ← ofReal_cdf μ x]
  have hs : (rankQuantile μ ⁻¹' Iic x) ∩ Ioo 0 1 =
      Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    constructor
    · intro h
      exact ⟨⟨h.2.1,(rankQuantile_le_iff μ h.2 x).1 h.1⟩,h.2⟩
    · intro h
      exact ⟨(rankQuantile_le_iff μ h.2 x).2 h.1.2,h.2⟩
  rw [hs]
  have he : Ioc 0 (cdf μ x) ∩ Ioo 0 1 = Ioo 0 (cdf μ x) ∪
      (if cdf μ x < 1 ∧ 0 < cdf μ x then {cdf μ x} else ∅) := by
    ext u
    by_cases h : cdf μ x < 1 ∧ 0 < cdf μ x
    · simp only [h, mem_inter_iff, mem_union, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        rcases H.1.2.lt_or_eq with hlt | heq
        · exact Or.inl ⟨H.1.1,hlt⟩
        · exact Or.inr heq
      · rintro (⟨H0,H1⟩ | rfl)
        · exact ⟨⟨H0,H1.le⟩,H0,H1.trans h.1⟩
        · exact ⟨⟨h.2,le_rfl⟩,h.2,h.1⟩
    · simp only [h, if_false, union_empty, mem_inter_iff, mem_Ioo, mem_Ioc]
      constructor
      · intro H
        refine ⟨H.1.1, lt_of_le_of_ne H.1.2 ?_⟩
        rintro rfl
        exact h ⟨H.2.2,H.2.1⟩
      · intro H
        exact ⟨⟨H.1,H.2.le⟩,H.1,H.2.trans_le (cdf_le_one μ x)⟩
  rw [he]
  split_ifs
  · have hd : Disjoint (Ioo (0:ℝ) (cdf μ x)) {cdf μ x} := by
      rw [disjoint_singleton_right]
      simp
    rw [measure_union hd (measurableSet_singleton _), measure_singleton,
      add_zero, Real.volume_Ioo, sub_zero]
  · rw [union_empty, Real.volume_Ioo, sub_zero]

/-- The sharp Gini bound for every real probability measure with finite second moment. -/
theorem gini_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hL : MemLp (fun x : ℝ ↦ x-m) 2 μ) :
    (∫ x : ℝ, ∫ y : ℝ, |x-y| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ x : ℝ, (x-m)^2 ∂μ) / 3) :=
  gini_of_rank_pushforward (rankQuantile μ) μ m (rankQuantile_measurable μ)
    (rankQuantile_mono μ) (rankQuantile_pushforward μ) hL

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_real
namespace DistanceVarianceGini

variable {A : Type*} [MeasurableSpace A]

/-- Angular aggregation given the standard projected distance and projected variance
averaging identities. No geometric facts about a particular sphere are assumed implicitly. -/
theorem directional_gini (σ : Measure A) [IsProbabilityMeasure σ] (V G : A → ℝ)
    (hV : Integrable V σ) (hn : 0 ≤ᵐ[σ] V) (hG : Integrable G σ)
    (hpoint : ∀ᵐ a ∂σ, G a ≤ 2 * Real.sqrt (V a / 3))
    (M Q c d : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hd : 0 < d)
    (hmean : (∫ a, G a ∂σ) = c * M)
    (hvariance : (∫ a, V a ∂σ) = Q / (2*d)) :
    M^2 ≤ 2 / (3*d*c^2) * Q := by
  have hS : MemLp (fun a ↦ Real.sqrt (V a / 3)) 2 σ := by
    apply (memLp_two_iff_integrable_sq
      ((show Continuous (fun t : ℝ ↦ Real.sqrt (t/3)) by fun_prop).comp_aestronglyMeasurable hV.aestronglyMeasurable)).2
    apply (hV.div_const 3).congr
    filter_upwards [hn] with a ha
    exact (Real.sq_sqrt (div_nonneg ha (by norm_num))).symm
  have hOne : MemLp (fun _ : A ↦ (1:ℝ)) 2 σ := memLp_const _
  have hI : Integrable (fun a ↦ Real.sqrt (V a / 3)) σ := hS.integrable (by norm_num)
  have C := integral_mul_norm_le_Lp_mul_Lq
    (f := fun a : A ↦ Real.sqrt (V a / 3)) (g := fun _ : A ↦ (1:ℝ))
    Real.HolderConjugate.two_two (by simpa using hS) (by simpa using hOne)
  have hS2 : (∫ a, (Real.sqrt (V a / 3))^2 ∂σ) = (Q / (2*d))/3 := by
    rw [← hvariance, ← integral_div]
    apply integral_congr_ae
    filter_upwards [hn] with a ha
    exact Real.sq_sqrt (div_nonneg ha (by norm_num))
  have CS : (∫ a, Real.sqrt (V a / 3) ∂σ) ≤ Real.sqrt ((Q / (2*d))/3) := by
    have HN (a : A) : ‖Real.sqrt (V a / 3)‖ = Real.sqrt (V a / 3) :=
      Real.norm_of_nonneg (Real.sqrt_nonneg _)
    have Hu : σ.real univ = 1 := by simp [Measure.real]
    simpa only [norm_one, mul_one, HN, Real.rpow_two,
      one_pow, integral_const, Hu, smul_eq_mul, Real.one_rpow, hS2,
      ← Real.sqrt_eq_rpow, Real.sqrt_one] using C
  have hMain : c*M ≤ 2 * Real.sqrt ((Q / (2*d))/3) := calc
    _ = ∫ a, G a ∂σ := hmean.symm
    _ ≤ ∫ a, 2 * Real.sqrt (V a / 3) ∂σ := integral_mono_ae hG (hI.const_mul _) hpoint
    _ ≤ _ := by rw [integral_const_mul]; linarith
  have hQ : 0 ≤ Q := by
    have hj : 0 ≤ ∫ a, V a ∂σ := integral_nonneg_of_ae hn
    rw [hvariance] at hj
    rcases div_nonneg_iff.mp hj with h | h
    · exact h.1
    · linarith [h.2]
  have hSq : (c*M)^2 ≤ (2*Real.sqrt (Q / (2*d) / 3))^2 :=
    pow_le_pow_left₀ (by positivity) hMain 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hSq
  have D : 0 < 3*d := by positivity
  have E : (2:ℝ)^2 * (Q / (2*d) / 3) = (2*Q)/(3*d) := by
    field_simp
  rw [E] at hSq
  have hSq' := (le_div_iff₀ D).1 hSq
  have X : M^2 ≤ (2*Q)/(3*d*c^2) :=
    (le_div_iff₀ (by positivity)).2 (by convert hSq' using 1; ring)
  convert X using 1
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.directional_gini
namespace DistanceVarianceGini

open scoped Real
open intervalIntegral

noncomputable def planarProj (θ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos θ + z.im * Real.sin θ

theorem planarProj_eq (θ : ℝ) (z : ℂ) :
    planarProj θ z = ‖z‖ * Real.cos (θ - z.arg) := by
  calc
    _ = Real.cos θ * (‖z‖ * Real.cos z.arg) +
        Real.sin θ * (‖z‖ * Real.sin z.arg) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      unfold planarProj
      ring
    _ = _ := by rw [Real.cos_sub]; ring

private theorem integral_abs_cos_pi :
    (∫ θ in (0:ℝ)..Real.pi, |Real.cos θ|) = 2 := by
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) Real.pi := by
    intro x
    simp [Real.cos_add_pi]
  have hp := hper.intervalIntegral_add_eq 0 (-(Real.pi/2))
  have hpi : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
  rw [zero_add, hpi] at hp
  rw [hp]
  calc
    _ = ∫ θ in -(Real.pi/2)..Real.pi/2, Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
    _ = 2 := by rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

private theorem integral_abs_cos_two_pi :
    (∫ θ in (0:ℝ)..(2*Real.pi), |Real.cos θ|) = 4 := by
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) Real.pi := by
    intro x
    simp [Real.cos_add_pi]
  have h := hper.intervalIntegral_add_eq Real.pi 0
  rw [zero_add, integral_abs_cos_pi] at h
  have H : (∫ θ in (0:ℝ)..Real.pi, |Real.cos θ|) +
      (∫ θ in Real.pi..(Real.pi+Real.pi), |Real.cos θ|) =
        ∫ θ in (0:ℝ)..(Real.pi+Real.pi), |Real.cos θ| :=
    integral_add_adjacent_intervals
      ((Real.continuous_cos.abs).intervalIntegrable _ _)
      ((Real.continuous_cos.abs).intervalIntegrable _ _)
  rw [integral_abs_cos_pi, h] at H
  rw [two_mul]
  linarith

theorem integral_abs_planarProj (z : ℂ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), |planarProj θ z|) = 4 * ‖z‖ := by
  have hp : Function.Periodic (fun θ : ℝ ↦ |Real.cos θ|) (2*Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  simp_rw [planarProj_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
  rw [intervalIntegral.integral_const_mul]
  have H := intervalIntegral.integral_comp_sub_right (f := (fun θ : ℝ ↦ |Real.cos θ|))
    (a := (0:ℝ)) (b := 2*Real.pi) z.arg
  rw [H]
  have L : 2*Real.pi-z.arg = -z.arg + 2*Real.pi := by ring
  rw [zero_sub, L, hp.intervalIntegral_add_eq (-z.arg) 0, zero_add, integral_abs_cos_two_pi]
  ring

theorem integral_sq_planarProj (z : ℂ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), (planarProj θ z)^2) = Real.pi * ‖z‖^2 := by
  have hp : Function.Periodic (fun θ : ℝ ↦ (Real.cos θ)^2) (2*Real.pi) := by
    intro x
    simp [Real.cos_add_two_pi]
  simp_rw [planarProj_eq, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  have H := intervalIntegral.integral_comp_sub_right (f := (fun θ : ℝ ↦ (Real.cos θ)^2))
    (a := (0:ℝ)) (b := 2*Real.pi) z.arg
  rw [H]
  have L : 2*Real.pi-z.arg = -z.arg + 2*Real.pi := by ring
  rw [zero_sub, L, hp.intervalIntegral_add_eq (-z.arg) 0, zero_add, integral_cos_sq]
  simp [Real.sin_two_pi]
  ring

end DistanceVarianceGini

#print axioms DistanceVarianceGini.integral_abs_planarProj
#print axioms DistanceVarianceGini.integral_sq_planarProj
namespace DistanceVarianceGini

noncomputable def planarAngles : Measure ℝ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Ioc 0 (2*Real.pi))

instance : IsProbabilityMeasure planarAngles := by
  constructor
  have hp : 0 < 2*Real.pi := by positivity
  rw [planarAngles, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne',
    ENNReal.ofReal_one]

theorem integral_planarAngles (f : ℝ → ℝ) :
    (∫ θ, f θ ∂planarAngles) = (2*Real.pi)⁻¹ * ∫ θ in 0..2*Real.pi, f θ := by
  unfold planarAngles
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]

theorem planarProj_abs_le (θ : ℝ) (z : ℂ) : |planarProj θ z| ≤ ‖z‖ := by
  rw [planarProj_eq, abs_mul, abs_of_nonneg (norm_nonneg z)]
  exact mul_le_of_le_one_right (norm_nonneg z) (abs_le.mpr
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem planarProj_sub (θ : ℝ) (x y : ℂ) :
    planarProj θ (x-y) = planarProj θ x-planarProj θ y := by
  simp only [planarProj, Complex.sub_re, Complex.sub_im]
  ring

private theorem continuous_planarProj : Continuous (fun p : ℝ × ℂ ↦ planarProj p.1 p.2) := by
  unfold planarProj
  fun_prop

private theorem continuous_planarProj_fixed (θ : ℝ) : Continuous (planarProj θ) :=
  continuous_planarProj.comp (continuous_const.prodMk continuous_id)

theorem integral_abs_planarProj_avg (z : ℂ) :
    (∫ θ, |planarProj θ z| ∂planarAngles) = (2/Real.pi) * ‖z‖ := by
  rw [integral_planarAngles, integral_abs_planarProj]
  field_simp
  norm_num

theorem integral_sq_planarProj_avg (z : ℂ) :
    (∫ θ, (planarProj θ z)^2 ∂planarAngles) = ‖z‖^2 / 2 := by
  rw [integral_planarAngles, integral_sq_planarProj]
  field_simp

/-- Planar Gini bound for actual Borel laws. The squared norm is measured about zero;
translate the law first when a tighter centered form is desired. -/
theorem gini_complex (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ.prod μ)^2 ≤
      (Real.pi^2/6) * (∫ z : ℂ, ‖z‖^2 ∂μ) := by
  let μ₂ := μ.prod μ
  let K : ℝ × (ℂ × ℂ) → ℝ :=
    fun p ↦ |planarProj p.1 (p.2.1-p.2.2)|
  let L : ℝ × ℂ → ℝ := fun p ↦ (planarProj p.1 p.2)^2
  let G : ℝ → ℝ := fun θ ↦ ∫ xy : ℂ × ℂ, K (θ,xy) ∂μ₂
  let V : ℝ → ℝ := fun θ ↦ ∫ z : ℂ, L (θ,z) ∂μ
  let M : ℝ := ∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ₂
  let Q : ℝ := 2 * ∫ z : ℂ, ‖z‖^2 ∂μ
  have hZ2 : Integrable (fun z : ℂ ↦ ‖z‖^2) μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  have hZ1 : Integrable (fun z : ℂ ↦ ‖z‖) μ := hZ.integrable (by norm_num)
  have hPair : Integrable (fun xy : ℂ × ℂ ↦ ‖xy.1-xy.2‖) μ₂ := by
    refine ((hZ1.comp_fst μ).add (hZ1.comp_snd μ)).mono' (by fun_prop) ?_
    filter_upwards [] with p
    change |‖p.1-p.2‖| ≤ ‖p.1‖+‖p.2‖
    rw [abs_of_nonneg (norm_nonneg _)]
    exact norm_sub_le _ _
  have hL : Integrable L (planarAngles.prod μ) := by
    refine (hZ2.comp_snd planarAngles).mono'
      ((continuous_planarProj.pow 2).aestronglyMeasurable) ?_
    filter_upwards [] with p
    change |(planarProj p.1 p.2)^2| ≤ ‖p.2‖^2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (planarProj p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (planarProj_abs_le _ _) 2
  have hK : Integrable K (planarAngles.prod μ₂) := by
    refine (hPair.comp_snd planarAngles).mono' ?_ ?_
    · exact (continuous_planarProj.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd |>.sub (continuous_snd.comp continuous_snd)))).abs.aestronglyMeasurable
    · filter_upwards [] with p
      change |(|planarProj p.1 (p.2.1-p.2.2)|)| ≤ ‖p.2.1-p.2.2‖
      rw [abs_abs]
      exact planarProj_abs_le _ _
  have hmean : (∫ θ, G θ ∂planarAngles) = (2/Real.pi)*M := by
    unfold G M
    rw [integral_integral_swap hK]
    simp_rw [show ∀ θ xy, K (θ,xy) = |planarProj θ (xy.1-xy.2)| from fun _ _ ↦ rfl,
      integral_abs_planarProj_avg, MeasureTheory.integral_const_mul]
  have hvar : (∫ θ, V θ ∂planarAngles) = Q/(2*2) := by
    unfold V Q
    rw [integral_integral_swap hL]
    simp_rw [show ∀ θ z, L (θ,z) = (planarProj θ z)^2 from fun _ _ ↦ rfl,
      integral_sq_planarProj_avg, integral_div]
    ring
  have hpoint (θ : ℝ) : G θ ≤ 2*Real.sqrt (V θ/3) := by
    let f := planarProj θ
    let ν := Measure.map f μ
    have hf : Measurable f := (continuous_planarProj_fixed θ).measurable
    have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hf.aemeasurable
    have hF2 : Integrable (fun z ↦ (f z)^2) μ := by
      refine hZ2.mono' ((continuous_planarProj_fixed θ).pow 2).aestronglyMeasurable ?_
      filter_upwards [] with p
      change |(f p)^2| ≤ ‖p‖^2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (planarProj_abs_le _ _) 2
    have hν2 : MemLp (fun x : ℝ ↦ x - 0) 2 ν := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).2
      apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
      change Integrable (fun z : ℂ ↦ (f z - 0)^2) μ
      simpa only [sub_zero] using hF2
    have Hg := gini_real ν 0 hν2
    have hZouter : StronglyMeasurable (fun x : ℝ ↦ ∫ y : ℝ, |x-y| ∂ν) :=
      StronglyMeasurable.integral_prod_right (f := fun x y : ℝ ↦ |x-y|)
        ((show Continuous (Function.uncurry (fun x y : ℝ ↦ |x-y|)) by fun_prop).stronglyMeasurable)
    simp only [sub_zero] at Hg
    rw [integral_map hf.aemeasurable hZouter.aestronglyMeasurable,
      integral_map hf.aemeasurable (show AEStronglyMeasurable (fun x : ℝ ↦ x^2) ν by fun_prop)] at Hg
    have Hmap (z : ℂ) : (∫ y : ℝ, |f z-y| ∂ν) = ∫ w : ℂ, |f z-f w| ∂μ :=
      integral_map hf.aemeasurable
        ((show Continuous (fun y : ℝ ↦ |f z-y|) by fun_prop).aestronglyMeasurable)
    simp_rw [Hmap] at Hg
    change (∫ z : ℂ, ∫ w : ℂ, |planarProj θ z-planarProj θ w| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ a : ℂ, f a ^ 2 ∂μ) / 3) at Hg
    simp_rw [← planarProj_sub θ] at Hg
    have hFixed : Integrable (fun xy : ℂ × ℂ ↦ |f (xy.1-xy.2)|) μ₂ := by
      refine hPair.mono' (((continuous_planarProj_fixed θ).comp
        (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable) ?_
      filter_upwards [] with xy
      rw [Real.norm_eq_abs, abs_abs]
      exact planarProj_abs_le _ _
    have hGF : (∫ z : ℂ, ∫ w : ℂ, |f (z-w)| ∂μ ∂μ) = G θ :=
      (integral_prod _ hFixed).symm
    change (∫ z : ℂ, ∫ w : ℂ, |f (z-w)| ∂μ ∂μ) ≤
      2 * Real.sqrt ((∫ a : ℂ, f a ^ 2 ∂μ) / 3) at Hg
    rwa [hGF] at Hg
  have hN : ∀ᵐ θ ∂planarAngles, 0 ≤ V θ :=
    Filter.Eventually.of_forall fun θ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
  have h := directional_gini planarAngles V G hL.integral_prod_left hN
    hK.integral_prod_left (Filter.Eventually.of_forall hpoint) M Q
    (2/Real.pi) 2 (by positivity)
    (integral_nonneg (fun _ ↦ norm_nonneg _)) (by norm_num) hmean hvar
  convert h using 1
  dsimp [Q]
  field_simp
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_complex
namespace DistanceVarianceGini
open scoped ComplexConjugate

theorem complex_dist_sq_moment (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖^2 ∂μ.prod μ) =
      2 * (∫ z : ℂ, ‖z‖^2 ∂μ) - 2 * ‖∫ z : ℂ, z ∂μ‖^2 := by
  have hZ2 : Integrable (fun z : ℂ ↦ ‖z‖^2) μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).1 hZ
  have hL : MemLp (fun z : ℂ ↦ z) 2 μ := (memLp_norm_iff (by fun_prop)).1 hZ
  have hI : Integrable (fun z : ℂ ↦ z) μ := hL.integrable (by norm_num)
  have hJ : Integrable (fun z : ℂ ↦ conj z) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hI
  have hL2 : Integrable (fun xy : ℂ × ℂ ↦ xy.1 * conj xy.2) (μ.prod μ) :=
    hI.smul_prod hJ
  have hLR : Integrable (fun xy : ℂ × ℂ ↦ (xy.1 * conj xy.2).re) (μ.prod μ) :=
    Complex.reCLM.integrable_comp hL2
  simp_rw [Complex.sq_norm (_-_), Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  have A := integral_sub ((hZ2.comp_fst μ).add (hZ2.comp_snd μ)) (hLR.const_mul 2)
  simp only [Pi.add_apply] at A
  rw [A, integral_add (hZ2.comp_fst μ) (hZ2.comp_snd μ), (integral_fun_fst (μ := μ) (ν := μ) (fun z : ℂ ↦ ‖z‖^2)),
    (integral_fun_snd (μ := μ) (ν := μ) (fun z : ℂ ↦ ‖z‖^2)),
    MeasureTheory.integral_const_mul]
  have hR : (∫ xy : ℂ × ℂ, (xy.1 * conj xy.2).re ∂μ.prod μ) =
      (∫ xy : ℂ × ℂ, xy.1 * conj xy.2 ∂μ.prod μ).re :=
    Complex.reCLM.integral_comp_comm hL2
  rw [hR, integral_prod_mul (fun z : ℂ ↦ z) (fun z : ℂ ↦ conj z), integral_conj]
  have H (z : ℂ) : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [H]
  simp [Measure.real]
  ring

theorem gini_complex_centered (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hZ : MemLp (fun z : ℂ ↦ ‖z‖) 2 μ) (hmean : (∫ z : ℂ, z ∂μ) = 0) :
    (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖ ∂μ.prod μ)^2 ≤
      (Real.pi^2/12) * (∫ xy : ℂ × ℂ, ‖xy.1-xy.2‖^2 ∂μ.prod μ) := by
  rw [complex_dist_sq_moment μ hZ, hmean]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero]
  convert gini_complex μ hZ using 1
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.gini_complex_centered


end NativeLow
