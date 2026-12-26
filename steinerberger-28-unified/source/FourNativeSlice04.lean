import FourNativeSlice03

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


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem pairDistVariance_agrees (μ : Measure E) :
    DistanceVarianceTight.pairDistVariance μ = pairDistanceVariance μ := by
  simp only [DistanceVarianceTight.pairDistVariance, pairDistanceVariance, innerSpaceMean, dist_eq_norm]

theorem uniform_centered_mean_coercivity :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {c : ℝ≥0∞} {μ : Measure E}, CenteredCappedLaw c μ →
      κ * (innerSpaceMean μ μ)^2 ≤ pairDistanceVariance μ := by
  obtain ⟨κ,hκ,hco⟩ := DistanceVarianceCoercive.uniform_distance_variance
    (isCompact_closedBall (0 : E) 2)
  refine ⟨κ,hκ,?_⟩
  intro c μ hμ
  let := hμ.probability
  let m : ℝ := ∫ p : E × E, dist p.1 p.2 ∂μ.prod μ
  have hd : Integrable (fun p : E × E ↦ dist p.1 p.2) (μ.prod μ) := by
    apply ((hμ.firstMoment.comp_fst μ).add (hμ.firstMoment.comp_snd μ)).mono' (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact norm_sub_le _ _
  have hd2 : Integrable (fun p : E × E ↦ dist p.1 p.2 ^ 2) (μ.prod μ) := by
    apply (((hμ.h₂.comp_fst μ).const_mul 2).add ((hμ.h₂.comp_snd μ).const_mul 2)).mono'
      (by fun_prop)
    filter_upwards [] with p
    change ‖dist p.1 p.2 ^ 2‖ ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_sub_le p.1 p.2
    rw [← dist_eq_norm] at h
    nlinarith [dist_nonneg (x := p.1) (y := p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have heq (p : E × E) : (dist p.1 p.2-m)^2 =
      (dist p.1 p.2 ^ 2 - (2*m) * dist p.1 p.2) + m^2 := by ring
  have hi := (hd2.sub (hd.const_mul (2*m))).add (integrable_const (m^2))
  have hv : Integrable (fun p : E × E ↦ (dist p.1 p.2-m)^2) (μ.prod μ) :=
    hi.congr (Filter.Eventually.of_forall fun p ↦ (heq p).symm)
  have H := hco μ hd hv
  change κ * m^2 ≤ ∫ p : E × E, (dist p.1 p.2-m)^2 ∂μ.prod μ at H
  simp_rw [heq] at H
  have HI := integral_add (hd2.sub (hd.const_mul (2*m))) (integrable_const (m^2))
  simp only [Pi.sub_apply] at HI
  rw [HI, integral_sub hd2 (hd.const_mul (2*m)), MeasureTheory.integral_const_mul] at H
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at H
  have hm : m = innerSpaceMean μ μ := by simp only [m, innerSpaceMean, dist_eq_norm]
  rw [hm] at H
  rw [pairDistanceVariance]
  simp only [dist_eq_norm] at H
  rw [← show innerSpaceMean μ μ = (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ) from rfl] at H
  nlinarith

private theorem cap_translate (c : ℝ≥0∞) (a : E) :
    (c • (volume : Measure E)).map (fun x ↦ x+a) = c • (volume : Measure E) := by
  rw [Measure.map_smul, map_add_right_eq_self]

theorem exists_centered_capped_minimizer_of_reference {c : ℝ≥0∞} (hc : c < ∞)
    (R : ℝ) (hR : 0 ≤ R)
    (hrefcap : 1 ≤ (c • (volume : Measure E)) (closedBall 0 R))
    (ref : ProbabilityMeasure E) (href : (ref : Measure E) ≤ c • (volume : Measure E))
    (hrefs : (ref : Measure E) (closedBall 0 R)ᶜ = 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨κ,hκ,hco⟩ := uniform_centered_mean_coercivity (E := E)
  let V := pairDistanceVariance (ref : Measure E)
  let M := Real.sqrt (max 0 (V / κ))
  let L := R + 2*M
  let K := closedBall (0:E) L
  let cap : Measure E := c • (volume : Measure E)
  have hML : 0 ≤ M := Real.sqrt_nonneg _
  have hRL : R ≤ L := by dsimp [L]; linarith
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKfin : cap K < ∞ := by
    change (c • (volume : Measure E)) K < ∞
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc hK.measure_lt_top
  have hrefK : (ref : Measure E) Kᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (closedBall_subset_closedBall hRL)) hrefs
  let Good : ProbabilityMeasure E → Prop := fun ν ↦
    Integrable (fun x : E ↦ ‖x‖^2) (ν : Measure E)
  have hgood (ν : ProbabilityMeasure E) (h : (ν : Measure E) Kᶜ = 0) : Good ν :=
    DistanceVarianceTight.secondMoment_of_compact_support hK ν h
  have hrepl (ν : ProbabilityMeasure E) (hν : (ν : Measure E) ≤ cap) (hν₂ : Good ν)
      (hvar : DistanceVarianceTight.pairDistVariance (ν : Measure E) ≤
        DistanceVarianceTight.pairDistVariance (ref : Measure E)) :
      ∃ σ : ProbabilityMeasure E, (σ : Measure E) ≤ cap ∧ (σ : Measure E) Kᶜ = 0 ∧
        DistanceVarianceTight.pairDistVariance (σ : Measure E) ≤
          DistanceVarianceTight.pairDistVariance (ν : Measure E) := by
    obtain ⟨ν',hν'cap,hν'₂,hν'0,hν'eq⟩ :=
      DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) ν hν hν₂
    have hn : CenteredCappedLaw c (ν' : Measure E) :=
      ⟨ν'.prop,hν'cap,hν'₂,hν'0⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees] at hν'eq hvar
    have hnV : pairDistanceVariance (ν' : Measure E) ≤ V := hν'eq.trans_le hvar
    let m := innerSpaceMean (ν' : Measure E) (ν' : Measure E)
    have hm : 0 ≤ m := integral_nonneg (fun _ ↦ norm_nonneg _)
    have hmsq : m^2 ≤ M^2 := by
      have hh : κ*m^2 ≤ V := (hco hn).trans hnV
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact ((le_div_iff₀ hκ).mpr (by simpa [mul_comm] using hh)).trans (le_max_right _ _)
    have htail : R + 2*m ≤ L := by dsimp [L]; nlinarith
    obtain ⟨σ,hσ,hσc,hσs,hσv⟩ := capped_tail_variance_nonincrease hn hc R L hR htail hrefcap
    refine ⟨⟨σ,hσ⟩,hσc,hσs,?_⟩
    rw [pairDistVariance_agrees, pairDistVariance_agrees]
    exact hσv.trans_eq hν'eq
  obtain ⟨μ,hμc,_,hμ₂,hmin⟩ :=
    DistanceVarianceTight.exists_global_capped_variance_min_of_good_replacement
      K hK cap hKfin Good ref href hrefK hgood hrepl
  obtain ⟨μ',hμ'cap,hμ'₂,hμ'0,hμ'eq⟩ :=
    DistanceVarianceTight.recenter_capped_variance cap (cap_translate c) μ hμc hμ₂
  refine ⟨μ', ⟨μ'.prop,hμ'cap,hμ'₂,hμ'0⟩, ?_⟩
  intro ν hν
  have hv := hmin ⟨ν,hν.probability⟩ hν.cap hν.h₂
  rw [pairDistVariance_agrees, pairDistVariance_agrees] at hμ'eq hv
  exact hμ'eq.trans_le hv

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer_of_reference

open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem exists_capped_unit_ball_radius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (c • (volume : Measure E)) (Metric.closedBall 0 r) = 1 := by
  let d := Module.finrank ℝ E
  let V := (volume : Measure E) (Metric.closedBall 0 1)
  let u := c * V
  have hV₀ : 0 < V := Metric.measure_closedBall_pos volume (0 : E) zero_lt_one
  have hVfin : V < ∞ := (isCompact_closedBall (0:E) 1).measure_lt_top
  have hu₀ : u ≠ 0 := mul_ne_zero hc₀ hV₀.ne'
  have hufin : u ≠ ∞ := (ENNReal.mul_lt_top hc hVfin).ne
  have hui₀ : u⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hufin
  have huifin : u⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hu₀
  let r := (u⁻¹).toReal ^ (d:ℝ)⁻¹
  have hp : 0 < (u⁻¹).toReal := ENNReal.toReal_pos hui₀ huifin
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  refine ⟨r, hr, ?_⟩
  have hpower : r ^ d = (u⁻¹).toReal :=
    Real.rpow_inv_natCast_pow hp.le (Nat.ne_of_gt hd)
  rw [Measure.smul_apply, smul_eq_mul, Measure.addHaar_closedBall' _ _ hr.le]
  change c * (ENNReal.ofReal (r ^ d) * V) = _
  rw [hpower, ENNReal.ofReal_toReal huifin, mul_left_comm c, ← show u = c * V from rfl]
  exact ENNReal.inv_mul_cancel hu₀ hufin

#print axioms VarianceTail.exists_capped_unit_ball_radius

end VarianceTail


open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem exists_centered_capped_minimizer
    (hd : 0 < Module.finrank ℝ E) {c : ℝ≥0∞} (hc : c < ∞) (hc₀ : c ≠ 0) :
    ∃ μ : Measure E, CenteredCappedLaw c μ ∧
      ∀ ν : Measure E, CenteredCappedLaw c ν → pairDistanceVariance μ ≤ pairDistanceVariance ν := by
  obtain ⟨R,hR,hmass⟩ := VarianceTail.exists_capped_unit_ball_radius (E:=E) hd hc hc₀
  let cap : Measure E := c • (volume : Measure E)
  let K := closedBall (0:E) R
  let ref : ProbabilityMeasure E := ⟨cap.restrict K, ⟨by rwa [Measure.restrict_apply_univ]⟩⟩
  have href : (ref : Measure E) ≤ cap := Measure.restrict_le_self
  have hzero : (ref : Measure E) Kᶜ = 0 := by
    change cap.restrict K Kᶜ = 0
    rw [Measure.restrict_apply' isClosed_closedBall.measurableSet, compl_inter_self, measure_empty]
  exact exists_centered_capped_minimizer_of_reference hc R hR.le hmass.ge ref href hzero

end VarianceCut
#print axioms VarianceCut.exists_centered_capped_minimizer

open MeasureTheory Set
open scoped ENNReal
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ)^2

noncomputable def uniformOn (v : ℝ≥0∞) (S : Set E) : Measure E :=
  (v⁻¹ • (volume : Measure E)).restrict S

structure CappedCentered (c : ℝ≥0∞) (μ : Measure E) : Prop where
  probability : IsProbabilityMeasure μ
  cap : μ ≤ c • (volume : Measure E)
  second : Integrable (fun x : E => ‖x‖^2) μ
  centered : (∫ x : E, x ∂μ) = 0

def SetCompetitor (v : ℝ≥0∞) (S : Set E) : Prop :=
  MeasurableSet S ∧ (volume : Measure E) S = v ∧
  Integrable (fun z : E × E => ‖z.1 - z.2‖^2) ((uniformOn v S).prod (uniformOn v S))

theorem variance_map_add (μ : Measure E) [IsProbabilityMeasure μ] (b : E) :
    pairVariance (μ.map (fun x : E => x + b)) = pairVariance μ := by
  have hf : Measurable (fun x : E => x + b) := by fun_prop
  have hp : Measurable (Prod.map (fun x : E => x + b) (fun x : E => x + b)) :=
    hf.prodMap hf
  unfold pairVariance
  rw [Measure.map_prod_map μ μ hf hf]
  rw [integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable,
    integral_map hp.aemeasurable (show Measurable (fun p : E × E => ‖p.1 - p.2‖) by fun_prop).aestronglyMeasurable]
  simp [Prod.map]

theorem uniformOn_probability (v : ℝ≥0∞) (S : Set E) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hS : (volume : Measure E) S = v) : IsProbabilityMeasure (uniformOn v S) := by
  constructor
  rw [uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, hS,
    ENNReal.inv_mul_cancel hv hvt]

theorem uniformOn_cap (v : ℝ≥0∞) (S : Set E) :
    uniformOn v S ≤ v⁻¹ • (volume : Measure E) :=
  Measure.restrict_le_self

theorem uniformOn_translate (v : ℝ≥0∞) (S : Set E) (b : E) :
    (uniformOn v S).map (fun x : E => x + b) =
      uniformOn v ((fun x : E => x - b) ⁻¹' S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight b
  have hT : (T : E → E) = fun x : E => x + b := rfl
  rw [← hT]
  unfold uniformOn
  have hs : T ⁻¹' ((fun x : E => x - b) ⁻¹' S) = S := by
    ext x
    simp [hT]
  calc
    _ = ((v⁻¹ • (volume : Measure E)).restrict (T ⁻¹' ((fun x : E => x - b) ⁻¹' S))).map T := by rw [hs]
    _ = _ := by
      rw [← T.measurableEmbedding.restrict_map, Measure.map_smul, hT, (measurePreserving_add_right volume b).map_eq]

theorem recenter_cap (c : ℝ≥0∞) (μ : Measure E) [IsProbabilityMeasure μ]
    (hcap : μ ≤ c • (volume : Measure E)) (h₂ : Integrable (fun x : E => ‖x‖^2) μ) :
    CappedCentered c (μ.map (fun x : E => x + -(∫ z : E, z ∂μ))) := by
  let b := -(∫ z : E, z ∂μ)
  let f := fun x : E => x + b
  have hf : Measurable f := by dsimp [f]; fun_prop
  change CappedCentered c (μ.map f)
  refine ⟨Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_, ?_⟩
  · have hh := Measure.map_mono hcap hf
    rwa [Measure.map_smul, show μ.map f = μ.map f from rfl,
      show Measure.map f (volume : Measure E) = volume from
      (measurePreserving_add_right volume b).map_eq] at hh
  · apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
    refine ((h₂.const_mul 2).add (integrable_const (2 * ‖b‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x+b‖ ^ 2 : ℝ)‖ ≤ 2 * ‖x‖^2 + 2 * ‖b‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_add_le x b, norm_nonneg (x+b), add_nonneg (norm_nonneg x) (norm_nonneg b),
      sq_nonneg (‖x‖-‖b‖), mul_nonneg (sub_nonneg.mpr (norm_add_le x b))
        (show 0 ≤ ‖x‖ + ‖b‖ + ‖x+b‖ by positivity)]
  · have hnorm : Integrable (fun x : E => ‖x‖) μ := by
      refine ((integrable_const (1 : ℝ)).add h₂).mono' (by fun_prop) ?_
      filter_upwards with x
      change ‖(‖x‖ : ℝ)‖ ≤ 1 + ‖x‖ ^ 2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖-1/2)]
    have hi : Integrable (fun x : E => x) μ := (integrable_norm_iff (by fun_prop)).mp hnorm
    rw [integral_map hf.aemeasurable (by fun_prop)]
    change (∫ x : E, x + b ∂μ) = 0
    rw [integral_add hi (integrable_const b)]
    simp [b]

theorem second_iff_pair_second (μ : Measure E) [IsProbabilityMeasure μ] :
    Integrable (fun x : E => ‖x‖^2) μ ↔
      Integrable (fun z : E × E => ‖z.1 - z.2‖^2) (μ.prod μ) := by
  constructor
  · intro h
    refine (((h.comp_fst μ).const_mul 2).add ((h.comp_snd μ).const_mul 2)).mono'
      ((show Measurable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) by fun_prop).aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(‖z.1-z.2‖^2 : ℝ)‖ ≤ 2 * ‖z.1‖^2 + 2 * ‖z.2‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (‖z.1‖-‖z.2‖), mul_nonneg (sub_nonneg.mpr (norm_sub_le z.1 z.2))
      (show 0 ≤ ‖z.1‖ + ‖z.2‖ + ‖z.1-z.2‖ by positivity)]
  · intro h
    obtain ⟨y,hy⟩ := h.prod_left_ae.exists
    refine ((hy.const_mul 2).add (integrable_const (2 * ‖y‖^2))).mono' (by fun_prop) ?_
    filter_upwards with x
    change ‖(‖x‖^2 : ℝ)‖ ≤ 2 * ‖x-y‖^2 + 2 * ‖y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    nlinarith [sq_nonneg (‖x-y‖-‖y‖), mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ ‖x-y‖ + ‖y‖ + ‖x‖ by positivity)]

def shell (a b : ℝ) : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem shell_measurable (a b : ℝ) : MeasurableSet (shell (E := E) a b) := by
  have h : Measurable (fun x : E => ‖x‖ ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem uniformOn_same_law_ae (v : ℝ≥0∞) (hv : v ≠ ∞)
    {S T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : uniformOn v S = uniformOn v T) : S =ᵐ[(volume : Measure E)] T := by
  have aux {P Q : Set E} (hp : MeasurableSet P) (hq : MeasurableSet Q)
      (heq : uniformOn v P = uniformOn v Q) : (volume : Measure E) (P \ Q) = 0 := by
    have h₀ := congrArg (fun m : Measure E => m (P \ Q)) heq
    rw [uniformOn, uniformOn, Measure.restrict_apply (hp.diff hq),
      Measure.restrict_apply (hp.diff hq), Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, inter_eq_left.mpr sdiff_subset] at h₀
    have hempty : (P \ Q) ∩ Q = ∅ := by ext x; simp
    rw [hempty, measure_empty, mul_zero] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (ENNReal.inv_ne_zero.mpr hv)
  exact ae_eq_set.mpr ⟨aux hS hT h, aux hT hS h.symm⟩

theorem global_capped_minimizer_to_sets_positive_hole (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (μ : Measure E) (hμ : CappedCentered v⁻¹ μ)
    (hmin : ∀ ν : Measure E, CappedCentered v⁻¹ ν → pairVariance μ ≤ pairVariance ν)
    (hshape : ∀ ν : Measure E, CappedCentered v⁻¹ ν →
      (∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ) →
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ ν = uniformOn v (shell a b)) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨a,b,ha,hab,hEq⟩ := hshape μ hμ hmin
  let S₀ : Set E := shell a b
  have hμS : μ = uniformOn v S₀ := hEq
  let : IsProbabilityMeasure μ := hμ.probability
  have hV : (volume : Measure E) S₀ = v := by
    have e := measure_univ (μ := μ)
    rw [hμS, uniformOn, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at e
    have e' := congrArg (fun u : ℝ≥0∞ => v * u) e
    simpa only [← mul_assoc, ENNReal.mul_inv_cancel hv hvt, one_mul, mul_one] using e'
  have hS₀ : SetCompetitor v S₀ := by
    refine ⟨shell_measurable a b, hV, ?_⟩
    rw [← hμS]
    exact (second_iff_pair_second μ).mp hμ.second
  have comp : ∀ S : Set E, SetCompetitor v S →
      ∃ z : E, ∃ ν : Measure E, CappedCentered v⁻¹ ν ∧
        ν = uniformOn v ((fun x : E => x - z) ⁻¹' S) ∧
          pairVariance ν = pairVariance (uniformOn v S) := by
    intro S h
    let σ := uniformOn v S
    let z := ∫ x : E, x ∂σ
    let : IsProbabilityMeasure σ := uniformOn_probability v S hv hvt h.2.1
    refine ⟨-z, σ.map (fun x : E => x + -z), ?_, uniformOn_translate v S (-z),
      variance_map_add σ (-z)⟩
    exact recenter_cap v⁻¹ σ (uniformOn_cap v S) ((second_iff_pair_second σ).mpr h.2.2)
  refine ⟨⟨a,b,ha,hab,hS₀,?_⟩, ?_⟩
  · intro S hS
    obtain ⟨z,ν,hν,_,hvar⟩ := comp S hS
    rw [← hμS, ← hvar]
    exact hmin ν hν
  · intro S hS hsmin
    obtain ⟨z,ν,hν,hνS,hvar⟩ := comp S hS
    have hνmin : ∀ ξ : Measure E, CappedCentered v⁻¹ ξ → pairVariance ν ≤ pairVariance ξ := by
      intro ξ hξ
      rw [hvar]
      exact (hsmin S₀ hS₀).trans (hμS ▸ hmin ξ hξ)
    obtain ⟨a',b',ha',hab',heq⟩ := hshape ν hν hνmin
    have hae : ((fun x : E => x-z) ⁻¹' S) =ᵐ[(volume : Measure E)] shell a' b' :=
      uniformOn_same_law_ae v hvt ((by fun_prop : Measurable (fun x : E => x-z)) hS.1)
        (shell_measurable a' b') (hνS.symm.trans heq)
    have hp : MeasurePreserving (fun x : E => x+z) volume volume :=
      measurePreserving_add_right volume z
    have he := hp.quasiMeasurePreserving.tendsto_ae.eventually hae
    refine ⟨-z,a',b',ha',hab',?_⟩
    filter_upwards [he] with x hx
    change (x + z - z ∈ S) = (x + z ∈ shell a' b') at hx
    change (x ∈ S) = (x - (-z) ∈ shell a' b')
    simpa only [add_sub_cancel_right, sub_neg_eq_add] using hx

end DistanceVarianceSet
#print axioms DistanceVarianceSet.global_capped_minimizer_to_sets_positive_hole


namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal
open MeasureTheory Set

theorem prescribed_volume_five_positive_hole_shell_from_capped_existence
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5)
    (hex : ∃ μ : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ μ ∧
      ∀ ν : Measure E, VarianceCut.CenteredCappedLaw v⁻¹ ν →
        VarianceCut.pairDistanceVariance μ ≤ VarianceCut.pairDistanceVariance ν) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  obtain ⟨μ, hμ, hmin⟩ := hex
  refine global_capped_minimizer_to_sets_positive_hole v hv hvt μ
    ⟨hμ.probability,hμ.cap,hμ.h₂,hμ.centered⟩ (fun ν hν => ?_) ?_
  · exact hmin ν ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
  · intro ν hν hνmin
    exact VarianceDFive.centered_minimizer_shell_dim_five_positive_hole hd
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt)
      ⟨hν.probability,hν.cap,hν.second,hν.centered⟩
      (fun ξ hξ => hνmin ξ ⟨hξ.probability,hξ.cap,hξ.h₂,hξ.centered⟩)

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_shell_from_capped_existence


namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, SetCompetitor v S →
        pairVariance (uniformOn v (shell (E := E) a b)) ≤ pairVariance (uniformOn v S)) ∧
    (∀ S : Set E, SetCompetitor v S →
      (∀ T : Set E, SetCompetitor v T → pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T)) →
      ∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) := by
  exact prescribed_volume_five_positive_hole_shell_from_capped_existence v hv hvt hd
    (VarianceCut.exists_centered_capped_minimizer (show 0 < Module.finrank ℝ E from by omega)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hv)) (ENNReal.inv_ne_zero.mpr hvt))

end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima




open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A positive-hole spherical shell cannot agree a.e. with a convex set. -/
theorem convex_not_ae_eq_positive_hole_shell {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : Set E} (hconv : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}) := by
  intro hAE
  let A : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let U : Set E := {x : E | a < ‖x‖^2 ∧ ‖x‖^2 < b}
  have hUopen : IsOpen U :=
    (isOpen_Ioi.preimage (continuous_norm.pow 2)).inter
      (isOpen_Iio.preimage (continuous_norm.pow 2))
  have hclos : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ (hconv.addHaar_frontier volume), ?_⟩
    · exact fun x hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hAB : closure K =ᵐ[(volume : Measure E)] A := hclos.trans hAE
  have hUc : U ⊆ closure K := by
    intro x hx
    by_contra hxc
    let T := U ∩ (closure K)ᶜ
    have hT : IsOpen T := hUopen.inter isClosed_closure.isOpen_compl
    have hzne : T.Nonempty := ⟨x, hx, hxc⟩
    have hsub : T ⊆ A \ closure K := fun _ hy => ⟨⟨hy.1.1.le,hy.1.2.le⟩,hy.2⟩
    exact (hT.measure_pos volume hzne).ne' (measure_mono_null hsub (ae_eq_set.mp hAB).2)
  obtain ⟨e,he⟩ := exists_norm_eq E (Real.sqrt_nonneg ((a+b)/2))
  have hesq : ‖e‖^2 = (a+b)/2 := by rw [he, Real.sq_sqrt (by linarith)]
  have heU : e ∈ U := ⟨by rw [hesq]; linarith, by rw [hesq]; linarith⟩
  have hnU : -e ∈ U := by simpa [U] using heU
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hUopen e heU
  let d := min (ε/2) (Real.sqrt a)
  have hd : 0 < d := lt_min (by positivity) (Real.sqrt_pos.mpr ha)
  let B : Set E := ball 0 d
  have hBclos : B ⊆ closure K := by
    intro z hz
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hε' : 2*‖z‖ < ε := by
      have hh := hnorm.trans_le (min_le_left (ε/2) (Real.sqrt a))
      linarith
    have hx : (2:ℝ) • z + e ∈ closure K := by
      apply hUc (hεU ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
      simpa using hε'
    have hzEq : (1/2:ℝ) • ((2:ℝ) • z + e) + (1/2:ℝ) • (-e) = z := by module
    rw [← hzEq]
    exact hconv.closure hx (hUc hnU) (by norm_num) (by norm_num) (by norm_num)
  have hBA : B ⊆ closure K \ A := by
    intro z hz
    refine ⟨hBclos hz, ?_⟩
    have hnorm : ‖z‖ < d := by simpa only [B,mem_ball,dist_zero_right] using hz
    have hh := hnorm.trans_le (min_le_right (ε/2) (Real.sqrt a))
    have hsq : ‖z‖^2 < a := by
      have h := pow_lt_pow_left₀ hh (norm_nonneg z) (by decide : (2:ℕ) ≠ 0)
      rwa [Real.sq_sqrt ha.le] at h
    exact fun hz => (not_le_of_gt hsq) hz.1
  exact (measure_ball_pos (volume : Measure E) 0 hd).ne'
    (measure_mono_null hBA (ae_eq_set.mp hAB).1)

end VarianceDFive
#print axioms VarianceDFive.convex_not_ae_eq_positive_hole_shell

namespace DistanceVarianceSet
open MeasureTheory Set
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem five_optimizer_no_convex_representative
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 5) {S : Set E} (hS : SetCompetitor v S)
    (hmin : ∀ T : Set E, SetCompetitor v T →
      pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T))
    {K : Set E} (hK : Convex ℝ K) :
    ¬ (K =ᵐ[(volume : Measure E)] S) := by
  intro hKS
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨z,a,b,ha,hab,h⟩ :=
    (prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima v hv hvt hd).2 S hS hmin
  let K' : Set E := (fun x : E => x + z) ⁻¹' K
  have hK' : Convex ℝ K' := by
    intro x hx y hy p q hp hq hpq
    change (p • x + q • y) + z ∈ K
    have hx' : x + z ∈ K := hx
    have hy' : y + z ∈ K := hy
    have hh := hK hx' hy' hp hq hpq
    have heq : p • (x + z) + q • (y + z) = (p • x + q • y) + z := by
      simp only [smul_add]
      rw [add_add_add_comm, ← add_smul, hpq, one_smul]
    rwa [heq] at hh
  have hp : MeasurePreserving (fun x : E => x + z) volume volume :=
    measurePreserving_add_right volume z
  apply VarianceDFive.convex_not_ae_eq_positive_hole_shell ha hab hK'
  filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually (hKS.trans h)] with x hx
  change (x + z ∈ K) = (x + z - z ∈ shell a b) at hx
  change (x + z ∈ K) = (a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b)
  simpa only [add_sub_cancel_right, shell, mem_ofPred_eq] using hx
end DistanceVarianceSet
#print axioms DistanceVarianceSet.five_optimizer_no_convex_representative

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
namespace DistanceVarianceSet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairEvariance (μ : Measure E) : ℝ≥0∞ :=
  evariance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ)

theorem pairEvariance_eq (μ : Measure E) [IsProbabilityMeasure μ] :
    pairEvariance μ = if Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)
      then ENNReal.ofReal (pairVariance μ) else ∞ := by
  classical
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hI := memLp_two_iff_integrable_sq hM
  unfold pairEvariance
  split_ifs with h
  · have hp := hI.mpr h
    rw [← hp.ofReal_variance_eq, variance_eq_sub hp]
    rfl
  · exact evariance_eq_top hM (fun q => h (hI.mp q))

theorem pairVariance_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (h : Integrable (fun p : E × E => ‖p.1 - p.2‖^2) (μ.prod μ)) :
    0 ≤ pairVariance μ := by
  have hM : AEStronglyMeasurable (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) := by fun_prop
  have hEq := variance_eq_sub ((memLp_two_iff_integrable_sq hM).mpr h)
  rw [← show variance (fun p : E × E => ‖p.1 - p.2‖) (μ.prod μ) = pairVariance μ from hEq]
  exact variance_nonneg _ _

theorem prescribed_volume_five_positive_hole_evariance_minimizer_and_all_optima
    (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) (hd : Module.finrank ℝ E = 5) :
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ SetCompetitor v (shell (E := E) a b) ∧
      ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairEvariance (uniformOn v (shell (E := E) a b)) ≤ pairEvariance (uniformOn v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      (∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairEvariance (uniformOn v S) ≤ pairEvariance (uniformOn v T)) →
      (∃ z : E, ∃ a b : ℝ, 0 < a ∧ a < b ∧ S =ᵐ[(volume : Measure E)]
        (fun x : E => x - z) ⁻¹' shell a b) ∧
      ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨⟨a,b,ha,hab,hB,hmin⟩,hclass⟩ :=
    prescribed_volume_five_positive_hole_shell_minimizer_and_all_optima (E:=E) v hv hvt hd
  let B := shell (E:=E) a b
  have probability (S : Set E) (hvol : (volume : Measure E) S = v) :
      IsProbabilityMeasure (uniformOn v S) := uniformOn_probability v S hv hvt hvol
  let _ := probability B hB.2.1
  have hbeq : pairEvariance (uniformOn v B) = ENNReal.ofReal (pairVariance (uniformOn v B)) := by
    rw [pairEvariance_eq, if_pos hB.2.2]
  refine ⟨⟨a,b,ha,hab,hB,?_⟩, ?_⟩
  · intro S hS hvol
    let _ := probability S hvol
    rw [show shell a b = B from rfl, hbeq, pairEvariance_eq]
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hmin S ⟨hS,hvol,h⟩)
    · exact le_top
  · intro S hS hvol hopt
    let _ := probability S hvol
    have hfin : Integrable (fun p : E × E => ‖p.1 - p.2‖^2)
        ((uniformOn v S).prod (uniformOn v S)) := by
      by_contra hn
      have hh := hopt B hB.1 hB.2.1
      rw [hbeq, pairEvariance_eq, if_neg hn] at hh
      exact ENNReal.ofReal_ne_top (top_unique hh)
    have hSC : SetCompetitor v S := ⟨hS,hvol,hfin⟩
    have hopt' : ∀ T : Set E, SetCompetitor v T →
        pairVariance (uniformOn v S) ≤ pairVariance (uniformOn v T) := by
      intro T hT
      let _ := probability T hT.2.1
      have hh := hopt T hT.1 hT.2.1
      rw [pairEvariance_eq, pairEvariance_eq, if_pos hfin, if_pos hT.2.2] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (pairVariance_nonneg _ hT.2.2)).mp hh
    exact ⟨hclass S hSC hopt', fun _ hK =>
      five_optimizer_no_convex_representative v hv hvt hd hSC hopt' hK⟩
end DistanceVarianceSet
#print axioms DistanceVarianceSet.prescribed_volume_five_positive_hole_evariance_minimizer_and_all_optima

end NativeLow
