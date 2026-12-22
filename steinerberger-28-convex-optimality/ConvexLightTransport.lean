import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure

open Set Metric MeasureTheory
open scoped ENNReal Pointwise
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform ambient volume on a measurable set, normalized when the mass is finite positive. -/
noncomputable def normalizedVolume (K : Set E) : Measure E :=
  ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K

theorem normalizedVolume_probability (K : Set E) (h0 : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) : IsProbabilityMeasure (normalizedVolume K) := ⟨by
  rw [normalizedVolume, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 hfin]⟩

/-- Pushing uniform volume through an invertible positive dilation and translation
commutes with normalizing volume. -/
theorem normalizedVolume_map_affinity (L : Set E) (hL : MeasurableSet L)
    (a : E) (r : ℝ) (hr : 0 < r) :
    let f : E → E := fun x => a + r • x
    (normalizedVolume (f ⁻¹' L)).map f = normalizedVolume L := by
  let f : E → E := fun x => a + r • x
  let s : E → E := fun x => r • x
  let t : E → E := fun x => a + x
  let w := ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : Measurable s := measurable_const.smul measurable_id
  have ht : Measurable t := measurable_const.add measurable_id
  have hf : Measurable f := ht.comp hs
  have htrans : (volume : Measure E).map t = volume := by
    ext T hT
    rw [Measure.map_apply ht hT]
    exact measure_preimage_add volume a T
  have hscale : (volume : Measure E).map f = w • volume := calc
    _ = ((volume : Measure E).map s).map t := (Measure.map_map ht hs).symm
    _ = _ := by
      rw [show (volume : Measure E).map s =
        ENNReal.ofReal (abs (r ^ Module.finrank ℝ E)⁻¹) • volume from
        Measure.map_addHaar_smul _ hr.ne', abs_of_pos (inv_pos.mpr (pow_pos hr _)),
        Measure.map_smul, htrans]
  have hmass : (volume : Measure E) (f ⁻¹' L) = w * (volume : Measure E) L := by
    rw [← Measure.map_apply hf hL, hscale, Measure.smul_apply, smul_eq_mul]
  change (normalizedVolume (f ⁻¹' L)).map f = normalizedVolume L
  rw [normalizedVolume, normalizedVolume, Measure.map_smul, ← Measure.restrict_map hf hL,
    hscale, Measure.restrict_smul, smul_smul, hmass,
    ENNReal.mul_inv (Or.inl hw0) (Or.inl hwt), mul_comm w⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hw0 hwt, mul_one]

/-- Local analytic definition; definitionally the same as VarianceCut.pairDistanceVariance,
but kept independent of the comparison modules for transport builds. -/
noncomputable def pairDistanceVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂μ.prod μ) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ) ^ 2

/-- Pair-distance variance scales by the square of the positive affine multiplier. -/
theorem pairDistanceVariance_map_affinity (μ : Measure E) [IsProbabilityMeasure μ]
    (a : E) (r : ℝ) (hr : 0 < r) :
    pairDistanceVariance (μ.map (fun x : E => a + r • x)) = r ^ 2 * pairDistanceVariance μ := by
  let g (z : E) := a + r • z
  have hg : Measurable g := measurable_const.add (measurable_const.smul measurable_id)
  have hg₂ := (hg.prodMap hg).aemeasurable (μ := μ.prod μ)
  have hdist : ∀ p : E × E, ‖g p.1 - g p.2‖ = r * ‖p.1 - p.2‖ := by
    intro p
    dsimp [g]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  change pairDistanceVariance (μ.map g) = _
  unfold pairDistanceVariance
  rw [Measure.map_prod_map μ μ hg hg, integral_map hg₂ (by fun_prop), integral_map hg₂ (by fun_prop)]
  change (∫ p : E × E, ‖g p.1-g p.2‖^2 ∂μ.prod μ) -
    (∫ p : E × E, ‖g p.1-g p.2‖ ∂μ.prod μ)^2 = _
  simp_rw [hdist, mul_pow, MeasureTheory.integral_const_mul]
  ring

/-- A convex set and its closure give the same uniform law, without assuming
that the convex set itself is Borel. -/
theorem normalizedVolume_convex_closure (K : Set E) (hK : Convex ℝ K) :
    normalizedVolume (closure K) = normalizedVolume K ∧
    (volume : Measure E) (closure K) = (volume : Measure E) K := by
  have heq : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hK.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hmass := measure_congr heq
  exact ⟨by rw [normalizedVolume, normalizedVolume, hmass, Measure.restrict_congr_set heq], hmass⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.normalizedVolume_probability
#print axioms ConvexDistancePolar.normalizedVolume_map_affinity
#print axioms ConvexDistancePolar.pairDistanceVariance_map_affinity
#print axioms ConvexDistancePolar.normalizedVolume_convex_closure

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The ambient volume of an affine preimage scales by the inverse Jacobian. -/
theorem volume_affinity_preimage (T : Set E) (hT : MeasurableSet T) (a : E)
    (r : ℝ) (hr : 0 < r) :
    (volume : Measure E) ((fun x : E => a + r • x) ⁻¹' T) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) * (volume : Measure E) T := by
  let f : E → E := fun x => a + r • x
  let s : E → E := fun x => r • x
  let t : E → E := fun x => a + x
  have hs : Measurable s := measurable_const.smul measurable_id
  have ht : Measurable t := measurable_const.add measurable_id
  have hf : Measurable f := ht.comp hs
  have htrans : (volume : Measure E).map t = volume := by
    ext A hA
    rw [Measure.map_apply ht hA]
    exact measure_preimage_add volume a A
  have hcomp : (volume : Measure E).map f = ((volume : Measure E).map s).map t :=
    (Measure.map_map ht hs).symm
  change (volume : Measure E) (f ⁻¹' T) = _
  rw [← Measure.map_apply hf hT, hcomp,
    show (volume : Measure E).map s =
      ENNReal.ofReal (abs (r ^ Module.finrank ℝ E)⁻¹) • volume from
      Measure.map_addHaar_smul _ hr.ne', abs_of_pos (inv_pos.mpr (pow_pos hr _)),
    Measure.map_smul, htrans, Measure.smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Positive affinities preserve centered-ball preimages with the corresponding radius. -/
theorem affinity_preimage_closedBall (a : E) (r t : ℝ) (hr : 0 < r) :
    (fun x : E => a + r • x) ⁻¹' closedBall a (r * t) = closedBall (0 : E) t := by
  ext x
  simp only [mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_le_mul_iff_right₀ hr]

theorem normalizedVolume_ae_mem (K : Set E) (hK : MeasurableSet K) :
    ∀ᵐ x ∂normalizedVolume K, x ∈ K := by
  rw [normalizedVolume, ← Measure.restrict_smul]
  exact ae_restrict_mem hK

theorem normalizedVolume_integrable_id (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) [IsFiniteMeasure (normalizedVolume K)] :
    Integrable (fun x : E => x) (normalizedVolume K) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  apply Integrable.of_bound continuous_id.stronglyMeasurable.aestronglyMeasurable R
  filter_upwards [normalizedVolume_ae_mem K hK] with x hx
  simpa [dist_zero_right] using hR hx

/-- A bounded closed convex body transports to a genuine centered closed convex
body in the unit ball. The affine transport also preserves normalized uniform
volume in the correct direction. -/
theorem closedConvex_normalization_data (K : Set E) (hK : IsClosed K)
    (hConv : Convex ℝ K) (hb : Bornology.IsBounded K)
    (hvol : (volume : Measure E) K ≠ 0) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let f : E → E := fun x => a + r • x
      let L := f ⁻¹' K
      IsClosed L ∧ Convex ℝ L ∧ 0 ∈ L ∧ L ⊆ closedBall (0 : E) 1 ∧
      (volume : Measure E) L ≠ 0 ∧
      (∫ x : E, x ∂normalizedVolume L) = 0 ∧
      (normalizedVolume L).map f = normalizedVolume K := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  let _ : IsProbabilityMeasure (normalizedVolume K) :=
    normalizedVolume_probability K hvol (hb.measure_lt_top.ne)
  have ha : a ∈ K := hConv.integral_mem hK
    (normalizedVolume_ae_mem K hK.measurableSet)
    (normalizedVolume_integrable_id K hK.measurableSet hb)
  obtain ⟨r,hr,hsub⟩ := hb.subset_closedBall_lt (0 : ℝ) a
  let f : E → E := fun x => a + r • x
  let L := f ⁻¹' K
  have hfC : Continuous f := continuous_const.add (continuous_const.smul continuous_id)
  have hLC : IsClosed L := hK.preimage hfC
  have hLcv : Convex ℝ L := (hConv.translate_preimage_right a).smul_preimage r
  have hL0 : 0 ∈ L := by simpa [L,f] using ha
  have hLsub : L ⊆ closedBall (0 : E) 1 := by
    rw [← affinity_preimage_closedBall a r 1 hr, mul_one]
    exact preimage_mono hsub
  have hLvol : (volume : Measure E) L ≠ 0 := by
    change (volume : Measure E) (f ⁻¹' K) ≠ 0
    rw [volume_affinity_preimage K hK.measurableSet a r hr]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne' hvol
  have hLb : Bornology.IsBounded L := isBounded_closedBall.subset hLsub
  let _ : IsProbabilityMeasure (normalizedVolume L) :=
    normalizedVolume_probability L hLvol hLb.measure_lt_top.ne
  have hmap : (normalizedVolume L).map f = normalizedVolume K :=
    normalizedVolume_map_affinity K hK.measurableSet a r hr
  have hfi := normalizedVolume_integrable_id L hLC.measurableSet hLb
  have hfs : Integrable (fun x : E => r • x) (normalizedVolume L) := Integrable.smul r hfi
  have hc : (∫ x : E, x ∂normalizedVolume L) = 0 := by
    have hh : a = a + r • (∫ x : E, x ∂normalizedVolume L) := calc
      a = ∫ x : E, x ∂((normalizedVolume L).map f) := by rw [hmap]
      _ = ∫ x : E, (a + r • x) ∂normalizedVolume L :=
        integral_map hfC.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
      _ = _ := by
        rw [integral_add (integrable_const a) hfs, integral_smul,
          integral_const, probReal_univ, one_smul]
    have hz : r • (∫ x : E, x ∂normalizedVolume L) = 0 :=
      add_left_cancel (hh.symm.trans (add_zero a).symm)
    exact (smul_eq_zero.mp hz).resolve_left hr.ne'
  exact ⟨r,hr,hLC,hLcv,hL0,hLsub,hLvol,hc,hmap⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.volume_affinity_preimage
#print axioms ConvexDistancePolar.affinity_preimage_closedBall
#print axioms ConvexDistancePolar.normalizedVolume_integrable_id
#print axioms ConvexDistancePolar.closedConvex_normalization_data

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The comparison of a normalized body with a centered ball transfers through
the same affinity on both competitors. -/
theorem transfer_ball_comparison_affinity
    (K : Set E) (hK : MeasurableSet K) (a : E) (r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (L : Set E) (hL : L = (fun x : E => a + r • x) ⁻¹' K)
    (hL0 : (volume : Measure E) L ≠ 0) (hLt : (volume : Measure E) L ≠ ∞)
    (hvol : (volume : Measure E) (closedBall (0 : E) t) = (volume : Measure E) L)
    (hcmp : pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) ≤
      pairDistanceVariance (normalizedVolume L))
    (hstrong : pairDistanceVariance (normalizedVolume L) =
      pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) →
      normalizedVolume L = normalizedVolume (closedBall (0 : E) t)) :
    (volume : Measure E) (closedBall a (r * t)) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a (r * t))) ≤
        pairDistanceVariance (normalizedVolume K) ∧
      (pairDistanceVariance (normalizedVolume K) =
        pairDistanceVariance (normalizedVolume (closedBall a (r * t))) →
        normalizedVolume K = normalizedVolume (closedBall a (r * t))) := by
  let f : E → E := fun x => a + r • x
  let B := closedBall a (r * t)
  let B0 := closedBall (0 : E) t
  have hpre : f ⁻¹' B = B0 := affinity_preimage_closedBall a r t hr
  have hmap : (normalizedVolume L).map f = normalizedVolume K := by
    rw [hL]
    exact normalizedVolume_map_affinity K hK a r hr
  have hBmap : (normalizedVolume B0).map f = normalizedVolume B := by
    rw [← hpre]
    exact normalizedVolume_map_affinity B isClosed_closedBall.measurableSet a r hr
  have V1 := volume_affinity_preimage B isClosed_closedBall.measurableSet a r hr
  have V2 := volume_affinity_preimage K hK a r hr
  change (volume : Measure E) (f ⁻¹' B) = _ at V1
  change (volume : Measure E) (f ⁻¹' K) = _ at V2
  rw [hpre, hvol, hL, V2] at V1
  let w := ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hVeq : (volume : Measure E) B = (volume : Measure E) K :=
    (ENNReal.mul_right_inj hw0 hwt).1 V1.symm
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hL0 hLt
  let _ : IsProbabilityMeasure (normalizedVolume B0) := normalizedVolume_probability B0
    (measure_closedBall_pos volume (0 : E) ht).ne' measure_closedBall_lt_top.ne
  change (volume : Measure E) B = (volume : Measure E) K ∧
    pairDistanceVariance (normalizedVolume B) ≤ pairDistanceVariance (normalizedVolume K) ∧
      (pairDistanceVariance (normalizedVolume K) = pairDistanceVariance (normalizedVolume B) →
        normalizedVolume K = normalizedVolume B)
  refine ⟨hVeq, ?_, ?_⟩
  · rw [← hBmap, ← hmap, pairDistanceVariance_map_affinity _ a r hr,
      pairDistanceVariance_map_affinity _ a r hr]
    exact mul_le_mul_of_nonneg_left hcmp (sq_nonneg r)
  · intro h
    rw [← hBmap, ← hmap, pairDistanceVariance_map_affinity _ a r hr,
      pairDistanceVariance_map_affinity _ a r hr] at h
    have he := hstrong (mul_left_cancel₀ (pow_ne_zero 2 hr.ne') h)
    rw [← hmap, ← hBmap, he]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.transfer_ball_comparison_affinity

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Canonical normalization of ambient volume on the centered closed unit ball. -/
noncomputable def unitBallProb : Measure E :=
  ((volume : Measure E) (closedBall (0 : E) 1))⁻¹ •
    (volume : Measure E).restrict (closedBall (0 : E) 1)

instance unitBallProb_isProbabilityMeasure : IsProbabilityMeasure (unitBallProb : Measure E) := ⟨by
  simp only [unitBallProb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (measure_closedBall_pos (μ := (volume : Measure E)) 0 zero_lt_one))
    (measure_closedBall_lt_top.ne)⟩

theorem unitBallProb_zero_singleton (hdim : 0 < Module.finrank ℝ E) :
    (unitBallProb : Measure E) {0} = 0 := by
  have h0 : (volume : Measure E) ({0} : Set E) = 0 := by
    simpa [hdim.ne'] using (Measure.addHaar_closedBall' (volume : Measure E) (0 : E) (r := 0) le_rfl)
  rw [unitBallProb, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton 0),
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_closedBall_self zero_le_one)), h0, smul_zero]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_isProbabilityMeasure
#print axioms ConvexDistancePolar.unitBallProb_zero_singleton

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Restricting normalized unit-ball volume to a measurable subset of positive volume
and renormalizing is exactly normalized ambient volume on that subset. -/
theorem unitBallProb_restrict_normalize (K : Set E) (hK : MeasurableSet K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hvol : (volume : Measure E) K ≠ 0) :
    (unitBallProb : Measure E) K ≠ 0 ∧
    (((unitBallProb : Measure E) K)⁻¹ • (unitBallProb : Measure E).restrict K) =
      ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K := by
  let a := (volume : Measure E) (closedBall (0 : E) 1)
  let b := (volume : Measure E) K
  have ha : a ≠ 0 := (measure_closedBall_pos (volume : Measure E) (0 : E) zero_lt_one).ne'
  have hat : a ≠ ∞ := measure_closedBall_lt_top.ne
  have hb : b ≠ 0 := hvol
  have hbt : b ≠ ∞ := (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top).ne
  have h1 : (unitBallProb : Measure E) K = a⁻¹ * b := by
    rw [unitBallProb, Measure.smul_apply, Measure.restrict_apply hK, inter_eq_left.mpr hsub]
    rfl
  have h2 : (unitBallProb : Measure E).restrict K = a⁻¹ • (volume : Measure E).restrict K := by
    rw [unitBallProb, Measure.restrict_smul, Measure.restrict_restrict hK, inter_eq_left.mpr hsub]
  constructor
  · rw [h1]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hat) hb
  · rw [h1, h2, smul_smul, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hat))
      (Or.inl (ENNReal.inv_ne_top.mpr ha)), inv_inv, mul_comm a b⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel ha hat, mul_one]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_restrict_normalize

namespace ConvexDistancePolar
open AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive finite ambient volume forces boundedness for a measurable convex set.
A fixed interior ball gives a fixed-radius ball in the midpoint direction of
any point of the set, contradicting compact approximation if the set is unbounded. -/
theorem convex_isBounded_of_positive_finite_volume (K : Set E) (hK : MeasurableSet K)
    (hcv : Convex ℝ K) (h0 : (volume : Measure E) K ≠ 0) (ht : (volume : Measure E) K ≠ ∞) :
    Bornology.IsBounded K := by
  have hspan : affineSpan ℝ K = ⊤ := by
    by_contra hh
    exact h0 (measure_mono_null (subset_affineSpan ℝ K)
      (Measure.addHaar_affineSubspace (volume : Measure E) _ hh))
  obtain ⟨a,ha⟩ := hcv.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have hbK : ball a r ⊆ K := hball.trans interior_subset
  let ε := (volume : Measure E) (ball (0 : E) (r / 2))
  have hε : 0 < ε := measure_ball_pos (volume : Measure E) 0 (half_pos hr)
  obtain ⟨Q,_,hQc,hQε⟩ := hK.exists_isCompact_sdiff_lt ht hε.ne'
  obtain ⟨R,hQR⟩ := hQc.isBounded.subset_closedBall a
  by_contra hnb
  have hnsub : ¬ K ⊆ closedBall a (2 * R + r) := fun h =>
    hnb (isBounded_closedBall.subset h)
  obtain ⟨x,hx,hfar⟩ := not_subset.mp hnsub
  have hxd : 2 * R + r < dist x a := lt_of_not_ge hfar
  let m := (1 / 2 : ℝ) • (x + a)
  have hm : dist m a = dist x a / 2 := by
    rw [dist_eq_norm, dist_eq_norm]
    have he : m - a = (1 / 2 : ℝ) • (x - a) := by
      dsimp only [m]
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    ring
  have hsmall : ball m (r / 2) ⊆ K \ Q := by
    intro y hy
    have hyd : dist y m < r / 2 := hy
    constructor
    · let z := (2 : ℝ) • y - x
      have hza : z - a = (2 : ℝ) • (y - m) := by
        dsimp only [z,m]
        module
      have hz : z ∈ ball a r := by
        rw [mem_ball, dist_eq_norm, hza, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [dist_eq_norm] at hyd
        linarith
      have hc := hcv hx (hbK hz) (show (0 : ℝ) ≤ 1/2 by norm_num)
        (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
      have he : (1/2 : ℝ) • x + (1/2 : ℝ) • z = y := by
        dsimp only [z]
        module
      rwa [he] at hc
    · intro hyQ
      have hyR : dist y a ≤ R := hQR hyQ
      have hmR := dist_triangle m y a
      rw [dist_comm m y, hm] at hmR
      linarith
  have hle : ε ≤ (volume : Measure E) (K \ Q) := by
    rw [show ε = (volume : Measure E) (ball m (r / 2)) from
      (Measure.addHaar_ball_center (volume : Measure E) m (r / 2)).symm]
    exact measure_mono hsmall
  exact (not_lt_of_ge hle) hQε

end ConvexDistancePolar

#print axioms ConvexDistancePolar.convex_isBounded_of_positive_finite_volume

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalizedVolume_eq_ae_of_equalVolume (K B : Set E) (hK : MeasurableSet K)
    (hB : MeasurableSet B) (hvol : (volume : Measure E) B = (volume : Measure E) K)
    (h0 : (volume : Measure E) K ≠ 0) (ht : (volume : Measure E) K ≠ ∞)
    (he : normalizedVolume K = normalizedVolume B) :
    K =ᵐ[(volume : Measure E)] B := by
  have h := congrArg (fun μ : Measure E => (volume : Measure E) K • μ) he
  have hr : (volume : Measure E).restrict K = (volume : Measure E).restrict B := by
    simpa only [normalizedVolume, hvol, smul_smul, ENNReal.mul_inv_cancel h0 ht,
      one_smul] using h
  rw [ae_eq_set]
  constructor
  · have hd : (K \ B) ∩ B = ∅ := by ext x; simp
    have hh := congrArg (fun μ : Measure E => μ (K \ B)) hr
    rwa [Measure.restrict_apply (hK.diff hB), Measure.restrict_apply (hK.diff hB),
      inter_eq_left.mpr sdiff_subset, hd, measure_empty] at hh
  · have hd : (B \ K) ∩ K = ∅ := by ext x; simp
    have hh := congrArg (fun μ : Measure E => μ (B \ K)) hr.symm
    rwa [Measure.restrict_apply (hB.diff hK), Measure.restrict_apply (hB.diff hK),
      inter_eq_left.mpr sdiff_subset, hd, measure_empty] at hh


/-- Interface exported by the normalized centered-star theorem, so the affine
transport can be checked without using the variance-comparison implementation. -/
def CenteredStarComparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ L : Set E, IsClosed L → 0 ∈ L → StarConvex ℝ 0 L →
    L ⊆ closedBall (0 : E) 1 → 4 ≤ Module.finrank ℝ E →
    (volume : Measure E) L ≠ 0 → (∫ x : E, x ∂normalizedVolume L) = 0 →
    let v := (unitBallProb : Measure E) L
    let t := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
    (volume : Measure E) (closedBall (0 : E) t) = (volume : Measure E) L ∧
      pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) ≤
        pairDistanceVariance (normalizedVolume L) ∧
      (pairDistanceVariance (normalizedVolume L) =
        pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) →
        normalizedVolume L = normalizedVolume (closedBall (0 : E) t))

/-- Once the centered bounded-star theorem is supplied, every closed bounded
positive-volume convex body has the same inequality and rigidity in original
coordinates, with the comparator centered at its actual centroid. -/
theorem closedConvex_variance_ge_centroid_ball
    (K : Set E) (hK : IsClosed K) (hConv : Convex ℝ K)
    (hbound : Bornology.IsBounded K) (hvol : (volume : Measure E) K ≠ 0)
    (hd : 4 ≤ Module.finrank ℝ E) (hCenteredStar : CenteredStarComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a t)) ≤
        pairDistanceVariance (normalizedVolume K) ∧
      (pairDistanceVariance (normalizedVolume K) =
        pairDistanceVariance (normalizedVolume (closedBall a t)) →
        K =ᵐ[(volume : Measure E)] closedBall a t) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨R,hR,hCL,hcv,h0,hsub,hLvol,hc,_⟩ :=
    closedConvex_normalization_data K hK hConv hbound hvol
  let L := (fun x : E => a + R • x) ⁻¹' K
  let η := (unitBallProb : Measure E)
  let v := η L
  let t := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
  have hv0 : v ≠ 0 := (unitBallProb_restrict_normalize L hCL.measurableSet hsub hLvol).1
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η L)
  have ht : 0 < t := Real.rpow_pos_of_pos hv _
  have hLt : (volume : Measure E) L ≠ ∞ :=
    ((isBounded_closedBall.subset hsub).measure_lt_top).ne
  have hcmp := hCenteredStar L hCL h0 (hcv.starConvex h0)
    hsub hd hLvol hc
  change (volume : Measure E) (closedBall (0 : E) t) = (volume : Measure E) L ∧
      pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) ≤
        pairDistanceVariance (normalizedVolume L) ∧
      (pairDistanceVariance (normalizedVolume L) =
        pairDistanceVariance (normalizedVolume (closedBall (0 : E) t)) →
        normalizedVolume L = normalizedVolume (closedBall (0 : E) t)) at hcmp
  obtain ⟨hEqVol,hineq,hRigid⟩ := transfer_ball_comparison_affinity K hK.measurableSet a R t
    hR ht L rfl hLvol hLt hcmp.1 hcmp.2.1 hcmp.2.2
  refine ⟨R*t, mul_pos hR ht, hEqVol, hineq, ?_⟩
  intro heq
  exact normalizedVolume_eq_ae_of_equalVolume K _ hK.measurableSet isClosed_closedBall.measurableSet
    hEqVol hvol hbound.measure_lt_top.ne (hRigid heq)

/-- Bounded convex bodies need not be assumed closed: their frontier has zero
volume, so the conclusion is unchanged after passing to their closure. -/
theorem convex_variance_ge_centroid_ball
    (K : Set E) (hConv : Convex ℝ K)
    (hbound : Bornology.IsBounded K) (hvol : (volume : Measure E) K ≠ 0)
    (hd : 4 ≤ Module.finrank ℝ E) (hCenteredStar : CenteredStarComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a t)) ≤
        pairDistanceVariance (normalizedVolume K) ∧
      (pairDistanceVariance (normalizedVolume K) =
        pairDistanceVariance (normalizedVolume (closedBall a t)) →
        K =ᵐ[(volume : Measure E)] closedBall a t) := by
  have heq : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hConv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  have hvol' : (volume : Measure E) (closure K) ≠ 0 := hV.trans_ne hvol
  obtain ⟨t, ht, hv, hh, hr⟩ := closedConvex_variance_ge_centroid_ball (closure K)
    isClosed_closure hConv.closure (isBounded_closure_of_isBounded hbound) hvol' hd hCenteredStar
  rw [hmap,hV] at hv
  rw [hmap] at hh hr
  exact ⟨t,ht,hv,hh,fun h => heq.symm.trans (hr h)⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.normalizedVolume_eq_ae_of_equalVolume
#print axioms ConvexDistancePolar.closedConvex_variance_ge_centroid_ball
#print axioms ConvexDistancePolar.convex_variance_ge_centroid_ball

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full positive-finite-volume formulation, with no boundedness, closedness or
measurability hypothesis on the convex competitor. The last conclusion is
equality of sets up to ambient-volume null sets. -/
theorem convex_finiteVolume_variance_ge_centroid_ball
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 4 ≤ Module.finrank ℝ E) (hCenteredStar : CenteredStarComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a t)) ≤
        pairDistanceVariance (normalizedVolume K) ∧
      (pairDistanceVariance (normalizedVolume K) =
        pairDistanceVariance (normalizedVolume (closedBall a t)) →
        K =ᵐ[(volume : Measure E)] closedBall a t) := by
  have hV := (normalizedVolume_convex_closure K hConv).2
  have hBc : Bornology.IsBounded (closure K) :=
    convex_isBounded_of_positive_finite_volume (closure K) isClosed_closure.measurableSet
      hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin)
  exact convex_variance_ge_centroid_ball K hConv (hBc.subset subset_closure) hvol hd hCenteredStar

end ConvexDistancePolar

#print axioms ConvexDistancePolar.convex_finiteVolume_variance_ge_centroid_ball
