import FourNativeSlice01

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
open MeasureTheory Set Metric
open scoped ENNReal

namespace VarianceHole

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- If a continuous cost sublevel and a closed unit ball induce equal capped
volume laws, the cost at the center cannot exceed the cost on its boundary. -/
theorem center_le_boundary_of_sublevel_eq_unitBall (f : E → ℝ) (hf : Continuous f)
    (τ : ℝ) (c : ℝ≥0∞) (hc : c ≠ 0)
    (h : (c • (volume : Measure E)).restrict {x | f x ≤ τ} =
      (c • (volume : Measure E)).restrict (closedBall 0 1))
    (e : E) (he : ‖e‖ = 1) : f 0 ≤ f e := by
  let ρ := c • (volume : Measure E)
  let S : Set E := {x | f x ≤ τ}
  have hSm : MeasurableSet S := (isClosed_Iic.preimage hf).measurableSet
  change ρ.restrict S = ρ.restrict (closedBall 0 1) at h
  have hpos (T : Set E) (hT : IsOpen T) (hTne : T.Nonempty) : ρ T ≠ 0 := by
    have hvol := ne_of_gt (hT.measure_pos volume hTne)
    change c * volume T ≠ 0
    exact mul_ne_zero hc hvol
  have h0 : f 0 ≤ τ := by
    by_contra! hbad
    let T : Set E := ball 0 1 ∩ {x | τ < f x}
    have hT : IsOpen T := isOpen_ball.inter (isOpen_Ioi.preimage hf)
    have hTne : T.Nonempty := ⟨0, by simp [T, hbad]⟩
    have hs : T ∩ S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxs⟩
      exact not_lt_of_ge (show f x ≤ τ from hxs) hx.2
    have hb : T ∩ closedBall 0 1 = T := inter_eq_left.mpr
      (fun x hx => ball_subset_closedBall hx.1)
    have hval := congrArg (fun μ : Measure E => μ T) h
    rw [Measure.restrict_apply hT.measurableSet, Measure.restrict_apply hT.measurableSet,
      hs, hb, measure_empty] at hval
    exact hpos T hT hTne hval.symm
  have hout (x : E) (hx : 1 < ‖x‖) : τ ≤ f x := by
    by_contra! hbad
    let T : Set E := (closedBall (0:E) 1)ᶜ ∩ {y | f y < τ}
    have hT : IsOpen T := isClosed_closedBall.isOpen_compl.inter (isOpen_Iio.preimage hf)
    have hTne : T.Nonempty := ⟨x, by simp [T, Metric.mem_closedBall, dist_zero_right, hx, hbad]⟩
    have hs : T ∩ S = T := inter_eq_left.mpr (fun y hy => show f y ≤ τ from le_of_lt hy.2)
    have hb : T ∩ closedBall 0 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy,hys⟩
      exact hy.1 hys
    have hval := congrArg (fun μ : Measure E => μ T) h
    rw [Measure.restrict_apply hT.measurableSet, Measure.restrict_apply hT.measurableSet,
      hs, hb, measure_empty] at hval
    exact hpos T hT hTne hval
  let g : ℝ → ℝ := fun t => f (t • e)
  have hg : Continuous g := hf.comp (by fun_prop)
  have hsubset : Ioi (1:ℝ) ⊆ {t | τ ≤ g t} := by
    intro t ht
    have ht' : 1 < t := ht
    apply hout
    simpa [norm_smul, he, abs_of_pos (zero_lt_one.trans ht')] using ht'
  have hcl := closure_minimal hsubset (isClosed_Ici.preimage hg)
  rw [closure_Ioi] at hcl
  have h1 : τ ≤ g 1 := hcl (by simp)
  exact h0.trans (by simpa [g] using h1)

end VarianceHole
#print axioms VarianceHole.center_le_boundary_of_sublevel_eq_unitBall

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace VarianceDFive
open VarianceCut

theorem sphere_closedBall_restrict_eq_ball (r : ℝ) :
    (volume : Measure Space).restrict (closedBall (0:Space) r) = volume.restrict (ball 0 r) := by
  apply Measure.restrict_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (Measure.addHaar_sphere volume (0:Space) r)
    intro x hx
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hx.1)
      (le_of_not_gt (fun h => hx.2 (by simpa only [mem_ball, dist_zero_right] using h)))
  · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]

theorem normalized_ball_five_as_closed_restrict :
    normalizedBallFive = (capFive • (volume : Measure Space)).restrict (closedBall 0 1) := by
  rw [normalizedBallFive, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball]
  rfl

theorem capFive_ne_zero : capFive ≠ 0 := by
  unfold capFive
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

theorem capFive_lt_top : capFive < ∞ := by
  unfold capFive
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))

theorem normalizedBallFive_centered_capped : CenteredCappedLaw capFive normalizedBallFive := by
  have hM : (capFive • (volume : Measure Space)) (ball 0 1) = 1 := by
    have h := normalized_ball_five_probability.measure_univ
    rwa [normalized_ball_five_as_restrict, Measure.restrict_apply_univ] at h
  rw [normalized_ball_five_as_restrict]
  exact symmetric_cap_restrict_feasible capFive (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball, dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball, dist_zero_right]) hM

theorem normalized_ball_five_cost_boundary_violated (e : Space) (he : ‖e‖ = 1) :
    let μ := normalizedBallFive
    let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
    f e < f 0 := by
  have hM : innerSpaceMean normalizedBallFive normalizedBallFive = 800/693 := normalized_ball_five_pair_mean
  have h0 : distancePotential normalizedBallFive 0 = 5/6 := by
    unfold distancePotential
    simp only [zero_sub, norm_neg]
    have q := radial_moment_normalized_ball_five 1
    norm_num at q
    exact q
  intro μ f
  change ‖e‖^2 - 2*innerSpaceMean μ μ*distancePotential μ e <
    ‖(0:Space)‖^2 - 2*innerSpaceMean μ μ*distancePotential μ 0
  change innerSpaceMean μ μ = 800/693 at hM
  change distancePotential μ 0 = 5/6 at h0
  rw [he,hM,h0]
  have h := normalized_ball_five_endpoint_gap (r := 1001/1000) (by norm_num) e he
  change (1001/1000-1)*(800/693:ℝ) ≤
      2*(1-((1001/1000:ℝ)^5)⁻¹)*(distancePotential μ e - 800/693 + 1001/1000-1) at h
  norm_num at h ⊢
  linarith only [h]

theorem normalized_ball_five_not_minimizer :
    ¬ (∀ ν : Measure Space, CenteredCappedLaw capFive ν →
      pairDistanceVariance normalizedBallFive ≤ pairDistanceVariance ν) := by
  intro hmin
  let μ := normalizedBallFive
  let hμ := normalizedBallFive_centered_capped
  let _ : IsProbabilityMeasure μ := hμ.probability
  let ω := capFive • (volume : Measure Space)
  obtain ⟨φ,hCont,hProfile⟩ := potential_radial_profile μ hμ.firstMoment normalized_ball_five_invariant
  let ψ (s : ℝ) := s - 2*innerSpaceMean μ μ*φ s
  let f (x : Space) := ‖x‖^2 - 2*innerSpaceMean μ μ*distancePotential μ x
  have hψ : Continuous ψ := continuous_id.sub (continuous_const.mul hCont)
  have hf : Continuous f := by
    exact (continuous_norm.pow 2).sub
      (continuous_const.mul (potential_lipschitz μ hμ.firstMoment).continuous)
  have hcost (x : Space) : f x = ψ (‖x‖^2) := by
    unfold f ψ
    rw [hProfile x]
  have he : ‖axis 1‖ = 1 := by rw [norm_axis, abs_one]
  let p (s : ℝ) := VarianceKernelAverage.kernelAverage μ (fun w : Space => ‖w‖) (Real.sqrt s • axis 1)
  let K := 2*innerSpaceMean μ μ
  have hK : 0 < K := mul_pos (by norm_num) (innerSpaceMean_pos_of_centeredCappedLaw hμ)
  have hp : StrictConcaveOn ℝ (Ici 0) p :=
    VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius μ hμ.firstMoment
      (by rw [finrank_space]; decide) normalized_ball_five_invariant (axis 1) he
  have hEq {s : ℝ} (hs : 0 ≤ s) : ψ s = s-K*p s := by
    have hn : ‖Real.sqrt s • axis 1‖^2 = s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    have hh := hcost (Real.sqrt s • axis 1)
    unfold f at hh
    rw [hn] at hh
    exact hh.symm
  have hsconv : StrictConvexOn ℝ (Ici 0) ψ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
    have hp' := hp.2 hx hy hxy ha hb hab
    rw [hEq hz, hEq hx, hEq hy]
    simp only [smul_eq_mul] at hp' ⊢
    nlinarith [mul_lt_mul_of_pos_left hp' hK]
  have hcoerce := coercive_adjusted_radial_profile μ hμ.firstMoment ψ hcost
  obtain ⟨τ,hMass,hCompact,hNonempty⟩ :=
    radial_coercive_unit_threshold (E := Space) capFive capFive_lt_top capFive_ne_zero ψ hψ hcoerce hsconv
  obtain ⟨b,hb⟩ := hCompact.exists_isGreatest hNonempty
  let S := {x : Space | ψ (‖x‖^2) ≤ τ}
  have hS : S = {x : Space | f x ≤ τ} := by
    ext x
    change (ψ (‖x‖^2) ≤ τ ↔ f x ≤ τ)
    rw [hcost x]
  have hSm : MeasurableSet S := by rw [hS]; exact (isClosed_Iic.preimage hf).measurableSet
  have hν := symmetric_cap_restrict_feasible capFive S hSm (Real.sqrt b)
    (fun x hx => Real.le_sqrt_of_sq_le (hb.2 ⟨sq_nonneg ‖x‖, hx⟩))
    (fun x => by simp [S]) hMass
  let ν := ω.restrict S
  let _ : IsProbabilityMeasure ν := hν.probability
  have hfa : Integrable f μ := hμ.h₂.sub
    ((integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment).const_mul _)
  have hfb : Integrable f ν := hν.h₂.sub
    ((integrable_distancePotential ν μ hν.firstMoment hμ.firstMoment).const_mul _)
  have hbt := capped_linear_cost_bathtub μ ω S hSm hμ.cap f τ hfa hfb
    (fun x hx => (hcost x).trans_le hx)
    (fun x hx => lt_of_not_ge (fun hh => hx ((hcost x).symm.trans_le hh)))
  have heq := hbt.2 (pair_variance_minimizer_first_variation hμ hν hmin)
  have hsub : ω.restrict {x | f x ≤ τ} = ω.restrict (closedBall 0 1) := by
    rw [← hS, ← heq]
    exact normalized_ball_five_as_closed_restrict
  exact (not_lt_of_ge (VarianceHole.center_le_boundary_of_sublevel_eq_unitBall f hf τ
    capFive capFive_ne_zero hsub (axis 1) he))
    (normalized_ball_five_cost_boundary_violated (axis 1) he)

end VarianceDFive
#print axioms VarianceDFive.normalized_ball_five_not_minimizer

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive
open VarianceCut

theorem ballLaw_five_dilate_centeredCap {c : ℝ≥0∞} {α : Measure Space}
    (hα : CenteredCappedLaw c α) {r : ℝ} (hr : 0 < r) :
    CenteredCappedLaw (c*(ENNReal.ofReal (r^5))⁻¹) (α.map (fun x : Space => r • x)) := by
  let _ := hα.probability
  let g (x : Space) := r • x
  have hg : Measurable g := by unfold g; fun_prop
  change CenteredCappedLaw _ (α.map g)
  refine ⟨α.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hα.cap hg
    rw [Measure.map_smul, Measure.map_addHaar_smul volume hr.ne', finrank_space,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
      smul_smul] at h
    exact h
  · exact finite_second_moment_map_positive_smul α hr hα.h₂
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    change (∫ x : Space, r • x ∂α) = 0
    rw [MeasureTheory.integral_smul, hα.centered, smul_zero]

theorem no_centered_five_ball_minimizer {c : ℝ≥0∞} {μ : Measure Space}
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    {r : ℝ} (hr : 0 < r) :
    μ ≠ (c • (volume : Measure Space)).restrict (closedBall 0 r) := by
  intro hball
  let ω := c • (volume : Measure Space)
  have hball' : μ = ω.restrict (ball 0 r) := by
    rw [hball, Measure.restrict_smul, sphere_closedBall_restrict_eq_ball, ← Measure.restrict_smul]
  let _ := hμ.probability
  have hMass : c*(ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15)) = 1 := by
    have h := measure_univ (μ := μ)
    rwa [hball', Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, volume_five_ball_pos hr] at h
  have hVol0 : ENNReal.ofReal (8*Real.pi^2/15) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hpow0 : ENNReal.ofReal (r^5) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hcap : capFive*(ENNReal.ofReal (r^5))⁻¹ = c := by
    have hm := congrArg (fun t : ℝ≥0∞ => t*(ENNReal.ofReal (8*Real.pi^2/15))⁻¹ *
      (ENNReal.ofReal (r^5))⁻¹) hMass
    calc
      _ = 1 * (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ * (ENNReal.ofReal (r^5))⁻¹ := by simp [capFive]
      _ = (c*(ENNReal.ofReal (r^5)*ENNReal.ofReal (8*Real.pi^2/15))) *
          (ENNReal.ofReal (8*Real.pi^2/15))⁻¹ * (ENNReal.ofReal (r^5))⁻¹ := hm.symm
      _ = c * (ENNReal.ofReal (r^5) * (ENNReal.ofReal (r^5))⁻¹) *
          (ENNReal.ofReal (8*Real.pi^2/15) * (ENNReal.ofReal (8*Real.pi^2/15))⁻¹) := by ac_rfl
      _ = c := by
        rw [ENNReal.mul_inv_cancel hVol0 ENNReal.ofReal_ne_top,
          ENNReal.mul_inv_cancel hpow0 ENNReal.ofReal_ne_top, mul_one, mul_one]
  have hmap : normalizedBallFive.map (fun x : Space => r • x) = μ := by
    rw [normalized_five_dilate_map hr, Measure.restrict_smul, smul_smul, mul_comm, ENNReal.ofReal_inv_of_pos (pow_pos hr _), hcap,
      ← Measure.restrict_smul, ← hball']
  apply normalized_ball_five_not_minimizer
  intro β hβ
  let β' := β.map (fun x : Space => r • x)
  have hβ' : CenteredCappedLaw c β' := by
    rw [← hcap]
    exact ballLaw_five_dilate_centeredCap hβ hr
  have h := hmin β' hβ'
  rw [← hmap] at h
  let _ := hβ.probability
  let _ := normalized_ball_five_probability
  change pairDistanceVariance (normalizedBallFive.map (fun x : Space => r • x)) ≤
    pairDistanceVariance (β.map (fun x : Space => r • x)) at h
  rw [pairDistanceVariance_map_positive_smul normalizedBallFive hr,
    pairDistanceVariance_map_positive_smul β hr] at h
  exact (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hr)).mp h

/-- In dimension five, every attained centered minimizer is a concentric
constant-density shell whose inner and outer radii are both positive and distinct. -/
theorem five_centered_minimizer_shell_positive_hole
    {c : ℝ≥0∞} {μ : Measure Space} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure Space, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure Space)).restrict {x : Space | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  obtain ⟨a,b,ha,hab,hEq⟩ := pair_variance_minimizer_shell_dim_ge_four_pos_width hc hc₀ hμ hmin
    (by rw [finrank_space]; decide)
  refine ⟨a,b,lt_of_le_of_ne ha ?_,hab,hEq⟩
  intro hz
  subst a
  have hr : 0 < Real.sqrt b := Real.sqrt_pos.2 hab
  have hset : {x : Space | (0:ℝ) ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} = closedBall 0 (Real.sqrt b) := by
    ext x
    rw [mem_closedBall, dist_zero_right]
    simp only [mem_ofPred_eq, sq_nonneg, true_and]
    exact (Real.le_sqrt (norm_nonneg _) hab.le).symm
  rw [hset] at hEq
  exact no_centered_five_ball_minimizer hμ hmin hr hEq

end VarianceDFive
#print axioms VarianceDFive.five_centered_minimizer_shell_positive_hole

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDFive
open VarianceCut

section IsometricTransport

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem capped_law_map_linearIsometryEquiv {μ : Measure E} {c : ℝ≥0∞}
    (hμ : CenteredCappedLaw c μ) (L : E ≃ₗᵢ[ℝ] F) :
    CenteredCappedLaw c (μ.map L) := by
  let _ := hμ.probability
  have hL := L.continuous.measurable
  refine ⟨μ.isProbabilityMeasure_map hL.aemeasurable, ?_, ?_, ?_⟩
  · have h := Measure.map_mono hμ.cap hL
    rwa [Measure.map_smul, L.measurePreserving.map_eq] at h
  · apply (integrable_map_measure (by fun_prop) hL.aemeasurable).2
    change Integrable (fun x : E => ‖L x‖^2) μ
    simpa only [L.norm_map] using hμ.h₂
  · rw [integral_map (f := fun y : F => y) hL.aemeasurable continuous_id.aestronglyMeasurable]
    rw [show (∫ x : E, L x ∂μ) = L (∫ x : E, x ∂μ) from
      L.toLinearIsometry.integral_comp_comm (fun x : E => x), hμ.centered, map_zero]

theorem pairVariance_map_linearIsometryEquiv (μ : Measure E) [IsProbabilityMeasure μ] (L : E ≃ₗᵢ[ℝ] F) :
    pairDistanceVariance (μ.map L) = pairDistanceVariance μ := by
  have hL := L.continuous.measurable
  have hL₂ := (hL.prodMap hL).aemeasurable (μ := μ.prod μ)
  have hnorm (p : E×E) : ‖L p.1-L p.2‖ = ‖p.1-p.2‖ := by rw [← L.map_sub, L.norm_map]
  unfold pairDistanceVariance innerSpaceMean
  rw [Measure.map_prod_map μ μ hL hL, integral_map hL₂ (by fun_prop), integral_map hL₂ (by fun_prop)]
  change (∫ p : E×E, ‖L p.1-L p.2‖^2 ∂μ.prod μ) - (∫ p : E×E, ‖L p.1-L p.2‖ ∂μ.prod μ)^2 =
    (∫ p : E×E, ‖p.1-p.2‖^2 ∂μ.prod μ) - (∫ p : E×E, ‖p.1-p.2‖ ∂μ.prod μ)^2
  simp_rw [hnorm]

theorem map_capped_shell_linearIsometryEquiv (c : ℝ≥0∞) (a b : ℝ) (L : E ≃ₗᵢ[ℝ] F) :
    (((c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}).map L) =
    ((c • (volume : Measure F)).restrict {x : F | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}) := by
  let ω := c • (volume : Measure E)
  let ω' := c • (volume : Measure F)
  let S := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  let S' := {x : F | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b}
  have hL := L.continuous.measurable
  have hpre : L ⁻¹' S' = S := by ext x; simp [S,S',L.norm_map]
  have hSm : MeasurableSet S' := (isClosed_Icc.preimage (by fun_prop : Continuous (fun x : F => ‖x‖^2))).measurableSet
  have hw : ω.map L = ω' := by
    unfold ω ω'
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  change (ω.restrict S).map L = ω'.restrict S'
  ext U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU,
    ← hpre, ← Set.preimage_inter, ← Measure.map_apply hL (hU.inter hSm), hw]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem map_linearIsometryEquiv_symm_cancel (μ : Measure E) (L : E ≃ₗᵢ[ℝ] F) :
    (μ.map L).map L.symm = μ := by
  rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
  have h : (L.symm : F → E) ∘ L = id := by funext x; exact L.symm_apply_apply x
  rw [h, Measure.map_id]

end IsometricTransport

/-- The positive-hole conclusion in any real finite-dimensional inner product
space of dimension five. It does not assert existence of a minimizer. -/
theorem centered_minimizer_shell_dim_five_positive_hole
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : Module.finrank ℝ E = 5) {c : ℝ≥0∞} {μ : Measure E}
    (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let L : E ≃ₗᵢ[ℝ] Space :=
    ((stdOrthonormalBasis ℝ E).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (hd.trans finrank_space.symm)))).trans
        (stdOrthonormalBasis ℝ Space).repr.symm
  let μ' := μ.map L
  have hμ' : CenteredCappedLaw c μ' := capped_law_map_linearIsometryEquiv hμ L
  have hmin' (ν : Measure Space) (hν : CenteredCappedLaw c ν) :
      pairDistanceVariance μ' ≤ pairDistanceVariance ν := by
    let _ := hμ.probability
    let _ := hν.probability
    exact (pairVariance_map_linearIsometryEquiv μ L).trans_le
      ((hmin _ (capped_law_map_linearIsometryEquiv hν L.symm)).trans_eq
        (pairVariance_map_linearIsometryEquiv ν L.symm))
  obtain ⟨a,b,ha,hab,hEq⟩ := five_centered_minimizer_shell_positive_hole hc hc₀ hμ' hmin'
  refine ⟨a,b,ha,hab,?_⟩
  have hh := congrArg (fun ν : Measure Space => ν.map L.symm) hEq
  rw [show μ' = μ.map L from rfl, map_linearIsometryEquiv_symm_cancel,
    map_capped_shell_linearIsometryEquiv] at hh
  exact hh

end VarianceDFive
#print axioms VarianceDFive.centered_minimizer_shell_dim_five_positive_hole

open MeasureTheory Set
open scoped ENNReal

namespace VarianceTail

theorem capacity_replacement {X : Type*} [MeasurableSpace X]
    (μ ρ : Measure X) [IsProbabilityMeasure μ] (S T : Set X)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (hμ : μ ≤ ρ) (hcap : 1 ≤ ρ S) (hfin : ρ S < ∞) :
    ∃ σ : Measure X, σ univ = μ Tᶜ ∧ σ Sᶜ = 0 ∧
      μ.restrict T + σ ≤ ρ ∧ (μ.restrict T + σ) Tᶜ = 0 ∧
      IsProbabilityMeasure (μ.restrict T + σ) := by
  let η := ρ.restrict S - μ.restrict S
  let a := μ Tᶜ
  let b := η univ
  have hres : μ.restrict S ≤ ρ.restrict S := Measure.restrict_mono_measure hμ S
  have hadd : η + μ.restrict S = ρ.restrict S :=
    Measure.sub_add_cancel_of_le hres
  have hbs : b + μ S = ρ S := by
    have h := congrArg (fun m : Measure X => m univ) hadd
    simpa [b, Measure.add_apply, Measure.restrict_apply_univ] using h
  have hab : a ≤ b := by
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    have hp' : μ T + a = 1 := by
      simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ S)
    calc
      a + μ S ≤ a + μ T := add_le_add le_rfl (measure_mono hST)
      _ = 1 := by simpa [add_comm] using hp'
      _ ≤ b + μ S := hbs ▸ hcap
  have hηρ : η ≤ ρ.restrict S := Measure.sub_le
  have hbtop : b ≠ ∞ := ne_of_lt <| calc
    b ≤ ρ.restrict S univ := hηρ univ
    _ = ρ S := Measure.restrict_apply_univ _
    _ < ∞ := hfin
  let σ : Measure X := (a / b) • η
  have hsm : σ univ = a := by
    change a / b * b = a
    exact ENNReal.div_mul_cancel' (fun e => le_antisymm (e ▸ hab) bot_le)
      (fun e => (hbtop e).elim)
  have hσ : σ ≤ η := by
    have hr : a / b ≤ 1 := by
      by_cases hb : b = 0
      · have ha : a = 0 := le_antisymm (hb ▸ hab) bot_le
        simp [ha]
      · exact (ENNReal.div_le_iff hb hbtop).2 (by simpa using hab)
    intro u
    change a / b * η u ≤ η u
    calc
      _ ≤ 1 * η u := by gcongr
      _ = _ := one_mul _
  have hσS : σ Sᶜ = 0 := by
    apply le_antisymm _ bot_le
    calc
      σ Sᶜ ≤ ρ.restrict S Sᶜ := (hσ.trans hηρ) _
      _ = 0 := by simp [Measure.restrict_apply hS.compl]
  have hdom : μ.restrict T + σ ≤ ρ := calc
    μ.restrict T + σ ≤ μ + η :=
      add_le_add Measure.restrict_le_self hσ
    _ = μ.restrict Sᶜ + ρ.restrict S := by
      conv_lhs => rw [← μ.restrict_compl_add_restrict hS]
      rw [add_assoc, add_comm (μ.restrict S), hadd]
    _ ≤ ρ.restrict Sᶜ + ρ.restrict S :=
      add_le_add (Measure.restrict_mono_measure hμ _) le_rfl
    _ = ρ := ρ.restrict_compl_add_restrict hS
  refine ⟨σ, hsm, hσS, hdom, ?_, ⟨?_⟩⟩
  · have hσT : σ Tᶜ = 0 :=
      le_antisymm ((measure_mono (compl_subset_compl.mpr hST)).trans_eq hσS) bot_le
    simp [Measure.add_apply, Measure.restrict_apply hT.compl, hσT]
  · rw [Measure.add_apply, Measure.restrict_apply_univ, hsm]
    have hp := congrArg (fun m : Measure X => m univ)
      (μ.restrict_add_restrict_compl hT)
    simpa [a, Measure.add_apply, Measure.restrict_apply_univ] using hp

#print axioms VarianceTail.capacity_replacement

end VarianceTail

open MeasureTheory Set

namespace VarianceTail

theorem no_increase_from_tail_moment_identities
    {X : Type*} [MeasurableSpace X] (σ τ : Measure X)
    [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (r P : X → ℝ) (R m p0 V V' δ : ℝ)
    (hR : 0 ≤ R) (hm : 0 ≤ m) (hmass : σ univ = τ univ)
    (hrτ : Integrable r τ)
    (hsσ : Integrable (fun x => r x ^ 2) σ)
    (hsτ : Integrable (fun x => r x ^ 2) τ)
    (hpσ : Integrable P σ) (hpτ : Integrable P τ)
    (hσ : ∀ᵐ x ∂σ, 0 ≤ r x ∧ r x ≤ R)
    (hτ : ∀ᵐ x ∂τ, R + 2*m ≤ r x)
    (hPσ : ∀ᵐ x ∂σ, -2*r x ≤ P x - p0)
    (hPτ : ∀ᵐ x ∂τ, P x - p0 ≤ 2*r x)
    (hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ)
    (hV : V' - V ≤ 2 * ((∫ x, r x ^ 2 ∂σ) - ∫ x, r x ^ 2 ∂τ) - 2*m*δ - δ^2) :
    V' ≤ V := by
  let a := τ.real univ
  have hreal : σ.real univ = a := congrArg ENNReal.toReal hmass
  have hmass' : (∫ _ : X, p0 ∂σ) = ∫ _ : X, p0 ∂τ := by
    simp [hreal, a]
  have hδ' : δ = (∫ x, (P x - p0) ∂σ) - ∫ x, (P x - p0) ∂τ := by
    rw [integral_sub hpσ (integrable_const p0), integral_sub hpτ (integrable_const p0),
      hmass', hδ]
    ring
  have hP1 : -2*R*a ≤ ∫ x, (P x - p0) ∂σ := by
    have b := integral_mono_ae (integrable_const (-2*R))
      (hpσ.sub (integrable_const p0))
      (hσ.and hPσ |>.mono fun x hx => show -2*R ≤ P x-p0 by linarith [hx.1.2, hx.2])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hP2 : (∫ x, (P x - p0) ∂τ) ≤ 2 * ∫ x, r x ∂τ := by
    have b := integral_mono_ae (hpτ.sub (integrable_const p0)) (hrτ.const_mul 2) hPτ
    simpa [MeasureTheory.integral_const_mul] using b
  have hQ1 : (∫ x, r x ^ 2 ∂σ) ≤ R^2*a := by
    have b := integral_mono_ae hsσ (integrable_const (R^2))
      (hσ.mono fun x hx => show r x ^ 2 ≤ R^2 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)])
    simpa [MeasureTheory.integral_const, hreal, smul_eq_mul, mul_comm] using b
  have hQ2 : (R^2+2*m*R)*a + 2*m*(∫ x, r x ∂τ) ≤ ∫ x, r x ^ 2 ∂τ := by
    have b := integral_mono_ae ((integrable_const (R^2+2*m*R)).add (hrτ.const_mul (2*m)))
      hsτ (hτ.mono fun x hx => show R^2+2*m*R+2*m*r x ≤ r x^2 by
        have h₁ : 0 ≤ r x + R := by linarith [hx]
        have h₂ : 0 ≤ r x-R-2*m := by linarith [hx]
        nlinarith [mul_nonneg h₁ h₂])
    change (∫ x, (R^2+2*m*R) + (2*m)*r x ∂τ) ≤ _ at b
    rw [integral_add (integrable_const _) (hrτ.const_mul _), MeasureTheory.integral_const,
      MeasureTheory.integral_const_mul, smul_eq_mul] at b
    change a*(R^2+2*m*R) + 2*m*(∫ x, r x ∂τ) ≤ _ at b
    linarith
  have hD : -2*R*a - 2*(∫ x, r x ∂τ) ≤ δ := by linarith
  have hDM := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2*m)
  nlinarith [sq_nonneg δ]

#print axioms VarianceTail.no_increase_from_tail_moment_identities

end VarianceTail

namespace VarianceCut

section TailMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem pair_square_sub_centroid (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (h₂ : Integrable (fun z : E => ‖z‖^2) μ) :
    (∫ p : E × E, ‖p.1 - p.2‖^2 ∂μ.prod μ) =
      2 * (∫ z, ‖z‖^2 ∂μ) - 2 * ‖∫ z : E, z ∂μ‖^2 := by
  have hid : Integrable (fun z : E => z) μ :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 h₁
  have hi : Integrable (fun p : E × E => (@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₁.mul_prod h₁).mono' (by fun_prop) (Filter.Eventually.of_forall (by
      intro p
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _))
  let b := ∫ z : E, z ∂μ
  have hz : (∫ p : E × E, (@inner ℝ E _ p.1 p.2) ∂μ.prod μ) = ‖b‖^2 := by
    rw [integral_prod _ hi]
    have he (x : E) : (∫ y : E, (@inner ℝ E _ x y) ∂μ) = (@inner ℝ E _ x b) := by
      simpa [innerSL_apply_apply, b] using (innerSL ℝ x).integral_comp_comm hid
    simp_rw [he]
    calc
      (∫ x : E, (@inner ℝ E _ x b) ∂μ) = ∫ x : E, (@inner ℝ E _ b x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
      _ = ‖b‖^2 := by rw [he b, real_inner_self_eq_norm_sq]
  have hs : Integrable (fun p : E × E => ‖p.1‖^2 - 2*(@inner ℝ E _ p.1 p.2)) (μ.prod μ) :=
    (h₂.comp_fst μ).sub (hi.const_mul 2)
  simp_rw [norm_sub_sq_real]
  rw [integral_add hs (h₂.comp_snd μ)]
  rw [integral_sub (show Integrable (fun p : E × E => ‖p.1‖^2) (μ.prod μ)
    from h₂.comp_fst μ) (hi.const_mul 2), MeasureTheory.integral_const_mul, hz]
  rw [integral_prod _ (h₂.comp_fst μ), integral_prod _ (h₂.comp_snd μ)]
  simp [b]
  ring

theorem distancePotential_deviation_at_origin (μ : Measure E) [IsProbabilityMeasure μ]
    (h₁ : Integrable (fun z : E => ‖z‖) μ) (x : E) :
    |distancePotential μ x - distancePotential μ 0| ≤ ‖x‖ := by
  change |(∫ y : E, ‖x-y‖ ∂μ) - ∫ y : E, ‖(0:E)-y‖ ∂μ| ≤ ‖x‖
  rw [← integral_sub (integrable_potential_slice μ x h₁)
    (integrable_potential_slice μ 0 h₁), ← Real.norm_eq_abs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : E, ‖x‖ ∂μ := integral_mono_ae
      ((integrable_potential_slice μ x h₁).sub (integrable_potential_slice μ 0 h₁)).norm
      (integrable_const _) (Filter.Eventually.of_forall fun y => by
        change ‖‖x-y‖ - ‖(0:E)-y‖‖ ≤ ‖x‖
        rw [Real.norm_eq_abs, zero_sub, norm_neg]
        simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (x - y) (-y))
    _ = _ := by simp

theorem mean_replacement_identity (μ ν ι σ τ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = ι + τ) (hν : ν = ι + σ)
    (hμ₁ : Integrable (fun z : E => ‖z‖) μ)
    (hν₁ : Integrable (fun z : E => ‖z‖) ν) :
    innerSpaceMean ν ν - innerSpaceMean μ μ =
      (∫ x, (distancePotential μ x + distancePotential ν x) ∂σ) -
      ∫ x, (distancePotential μ x + distancePotential ν x) ∂τ := by
  have hfμ : Integrable (fun x => distancePotential μ x + distancePotential ν x) μ :=
    (integrable_distancePotential μ μ hμ₁ hμ₁).add
      (integrable_distancePotential μ ν hμ₁ hν₁)
  have hfν : Integrable (fun x => distancePotential μ x + distancePotential ν x) ν :=
    (integrable_distancePotential ν μ hν₁ hμ₁).add
      (integrable_distancePotential ν ν hν₁ hν₁)
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hι : ι ≤ μ := hμ ▸ Measure.le_add_right (le_refl ι)
  have hτ : τ ≤ μ := hμ ▸ Measure.le_add_left (le_refl τ)
  have hσ : σ ≤ ν := hν ▸ Measure.le_add_left (le_refl σ)
  have hsplitμ : (∫ x, P x ∂μ) = (∫ x, P x ∂ι) + ∫ x, P x ∂τ := by
    rw [hμ, integral_add_measure (hfμ.mono_measure hι) (hfμ.mono_measure hτ)]
  have hsplitν : (∫ x, P x ∂ν) = (∫ x, P x ∂ι) + ∫ x, P x ∂σ := by
    rw [hν, integral_add_measure (hfμ.mono_measure hι) (hfν.mono_measure hσ)]
  have hmu : (∫ x, P x ∂μ) = innerSpaceMean μ μ + innerSpaceMean μ ν := by
    unfold P
    rw [integral_add (integrable_distancePotential μ μ hμ₁ hμ₁)
      (integrable_distancePotential μ ν hμ₁ hν₁), potential_integral μ μ hμ₁ hμ₁,
      potential_integral μ ν hμ₁ hν₁]
  have hnu : (∫ x, P x ∂ν) = innerSpaceMean μ ν + innerSpaceMean ν ν := by
    unfold P
    rw [integral_add (integrable_distancePotential ν μ hν₁ hμ₁)
      (integrable_distancePotential ν ν hν₁ hν₁), potential_integral ν μ hν₁ hμ₁,
      potential_integral ν ν hν₁ hν₁, innerSpaceMean_symm ν μ]
  change _ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ
  linarith

end TailMoments
end VarianceCut

#print axioms VarianceCut.pair_square_sub_centroid
#print axioms VarianceCut.distancePotential_deviation_at_origin
#print axioms VarianceCut.mean_replacement_identity

namespace VarianceCut

section ActualTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem capped_tail_variance_nonincrease {c : ℝ≥0∞} {μ : Measure E}
    (h : CenteredCappedLaw c μ) (hc : c < ∞) (R L : ℝ) (hR : 0 ≤ R)
    (hL : R + 2 * innerSpaceMean μ μ ≤ L)
    (hcap : 1 ≤ (c • (volume : Measure E)) (Metric.closedBall 0 R)) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≤ c • (volume : Measure E) ∧
      ν (Metric.closedBall 0 L)ᶜ = 0 ∧ pairDistanceVariance ν ≤ pairDistanceVariance μ := by
  let := h.probability
  let S := Metric.closedBall (0:E) R
  let T := Metric.closedBall (0:E) L
  let ρ := c • (volume : Measure E)
  let m := innerSpaceMean μ μ
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hSL : R ≤ L := by linarith
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hST : S ⊆ T := Metric.closedBall_subset_closedBall hSL
  have hcapfin : ρ S < ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc (isCompact_closedBall (0:E) R).measure_lt_top
  obtain ⟨σ, hmass, hσS, hdom, hsupp, hprob⟩ :=
    VarianceTail.capacity_replacement μ ρ S T hS hT hST h.cap hcap hcapfin
  let ι := μ.restrict T
  let τ := μ.restrict Tᶜ
  let ν := ι+σ
  let : IsProbabilityMeasure ν := hprob
  have hσν : σ ≤ ν := Measure.le_add_left (le_refl _)
  let : IsFiniteMeasure σ := MeasureTheory.isFiniteMeasure_of_le _ hσν
  have hιμ : ι ≤ μ := Measure.restrict_le_self
  have hτμ : τ ≤ μ := Measure.restrict_le_self
  have hμsplit : μ = ι + τ := (μ.restrict_add_restrict_compl hT).symm
  have hσr : ∀ᵐ x ∂σ, 0 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
    have hAE : ∀ᵐ x ∂σ, x ∈ S := by rwa [ae_iff]
    filter_upwards [hAE] with x hx
    exact ⟨norm_nonneg _, by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx⟩
  have hτr : ∀ᵐ x ∂τ, R+2*m ≤ ‖x‖ := by
    filter_upwards [ae_restrict_mem hT.compl] with x hx
    have hlt : L < ‖x‖ := by simpa [T, Metric.mem_closedBall, dist_zero_right] using hx
    exact hL.trans hlt.le
  have hσ₂ : Integrable (fun x : E => ‖x‖^2) σ := by
    apply (integrable_const (R^2)).mono' (by fun_prop)
    filter_upwards [hσr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 hR)]
  have hν₂ : Integrable (fun x : E => ‖x‖^2) ν :=
    (h.h₂.mono_measure hιμ).add_measure hσ₂
  have hν₁ : Integrable (fun x : E => ‖x‖) ν := by
    apply ((integrable_const (1:ℝ)).add hν₂).mono' (by fun_prop)
    exact Filter.Eventually.of_forall (by
      intro x
      change ‖‖x‖‖ ≤ 1 + ‖x‖^2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1/2)])
  let P := fun x => distancePotential μ x + distancePotential ν x
  have hPσ : Integrable P σ :=
    ((integrable_distancePotential ν μ hν₁ h.firstMoment).add
      (integrable_distancePotential ν ν hν₁ hν₁)).mono_measure hσν
  have hPτ : Integrable P τ :=
    ((integrable_distancePotential μ μ h.firstMoment h.firstMoment).add
      (integrable_distancePotential μ ν h.firstMoment hν₁)).mono_measure hτμ
  have hdlo (x : E) : -2 * ‖x‖ ≤ P x - P 0 := by
    have a := neg_le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := neg_le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  have hdhi (x : E) : P x - P 0 ≤ 2 * ‖x‖ := by
    have a := le_of_abs_le (distancePotential_deviation_at_origin μ h.firstMoment x)
    have b := le_of_abs_le (distancePotential_deviation_at_origin ν hν₁ x)
    dsimp [P]
    linarith
  let δ := innerSpaceMean ν ν - m
  have hδ : δ = (∫ x, P x ∂σ) - ∫ x, P x ∂τ :=
    mean_replacement_identity μ ν ι σ τ hμsplit rfl h.firstMoment hν₁
  have hQμ : (∫ x : E, ‖x‖^2 ∂μ) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂τ) := by
    rw [hμsplit, integral_add_measure (h.h₂.mono_measure hιμ) (h.h₂.mono_measure hτμ)]
  have hQν : (∫ x : E, ‖x‖^2 ∂ν) = (∫ x : E, ‖x‖^2 ∂ι)+(∫ x : E, ‖x‖^2 ∂σ) :=
    integral_add_measure (h.h₂.mono_measure hιμ) hσ₂
  have hV : pairDistanceVariance ν - pairDistanceVariance μ ≤
      2*((∫ x : E, ‖x‖^2 ∂σ)-(∫ x : E, ‖x‖^2 ∂τ))-2*m*δ-δ^2 := by
    rw [pairDistanceVariance, pairDistanceVariance, pair_square_sub_centroid ν hν₁ hν₂,
      centered_pair_square μ h.firstMoment h.h₂ h.centered, hQμ, hQν]
    dsimp [m, δ]
    nlinarith [sq_nonneg (‖∫ z : E, z ∂ν‖)]
  exact ⟨ν, hprob, hdom, hsupp,
    VarianceTail.no_increase_from_tail_moment_identities σ τ (fun x => ‖x‖) P
      R m (P 0) (pairDistanceVariance μ) (pairDistanceVariance ν) δ hR hm
      (by simpa [τ, Measure.restrict_apply_univ] using hmass) (h.firstMoment.mono_measure hτμ)
      hσ₂ (h.h₂.mono_measure hτμ) hPσ hPτ hσr hτr
      (Filter.Eventually.of_forall hdlo) (Filter.Eventually.of_forall hdhi) hδ hV⟩

end ActualTail
end VarianceCut

#print axioms VarianceCut.capped_tail_variance_nonincrease

end NativeLow
