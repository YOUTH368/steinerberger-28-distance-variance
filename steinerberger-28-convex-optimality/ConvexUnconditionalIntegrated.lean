import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import BandBase
import RadialPotentialComparison
import GeFiveAll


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

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Homothetic radial sectors have the expected volume scaling, no smooth coordinate proof needed. -/
theorem volume_sector_smul_closedBall (A : Set E)
    (hA : ∀ (x : E) (t : ℝ), 0 < t → (t • x ∈ A ↔ x ∈ A))
    (R t : ℝ) (ht : 0 < t) :
    volume (A ∩ closedBall (0 : E) (t * R)) =
      ENNReal.ofReal (t ^ Module.finrank ℝ E) * volume (A ∩ closedBall (0 : E) R) := by
  have hset : A ∩ closedBall (0 : E) (t * R) = t • (A ∩ closedBall (0 : E) R) := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨t⁻¹ • x, ⟨(hA x _ (inv_pos.mpr ht)).2 hxA, ?_⟩, ?_⟩
      · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ht)]
        rw [mem_closedBall, dist_zero_right] at hxB
        calc
          t⁻¹ * ‖x‖ ≤ t⁻¹ * (t * R) := mul_le_mul_of_nonneg_left hxB (inv_nonneg.mpr ht.le)
          _ = R := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      · change t • (t⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      refine ⟨(hA y t ht).2 hyA, ?_⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      rw [mem_closedBall, dist_zero_right] at hyB
      exact mul_le_mul_of_nonneg_left hyB ht.le
  rw [hset, Measure.addHaar_smul_of_nonneg volume ht.le]

noncomputable def rayDirection (x : E) : E := ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rayDirection_pos_smul (x : E) (t : ℝ) (ht : 0 < t) :
    rayDirection (t • x) = rayDirection x := by
  unfold rayDirection
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

theorem measurable_rayDirection : Measurable (rayDirection : E → E) := by
  unfold rayDirection
  fun_prop

theorem volume_direction_sector_closedBall (S : Set E) (r : ℝ) (hr : 0 < r) :
    volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        volume (rayDirection ⁻¹' S ∩ closedBall (0 : E) 1) := by
  have hcone : ∀ (x : E) (t : ℝ), 0 < t →
      (t • x ∈ rayDirection ⁻¹' S ↔ x ∈ rayDirection ⁻¹' S) := by
    intro x t ht
    exact Eq.to_iff (congrArg (· ∈ S) (rayDirection_pos_smul x t ht))
  simpa using volume_sector_smul_closedBall (rayDirection ⁻¹' S) hcone 1 r hr

/-- Exact CDF of the radius on a directional event under normalized unit-ball volume. -/
theorem cap_unitBall_direction_radius_le (c : ℝ≥0∞) (S : Set E)
    (hS : MeasurableSet S) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
      (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        ((c • (volume : Measure E)).restrict (closedBall (0 : E) 1)) (rayDirection ⁻¹' S) := by
  have hpre := measurable_rayDirection hS
  rw [Measure.restrict_apply (hpre.inter isClosed_closedBall.measurableSet),
    Measure.restrict_apply hpre]
  have hsub : rayDirection ⁻¹' S ∩ closedBall (0 : E) r ⊆ closedBall (0 : E) 1 :=
    inter_subset_right.trans (closedBall_subset_closedBall hr1)
  rw [inter_eq_left.mpr hsub]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [volume_direction_sector_closedBall S r hr, mul_left_comm]

end ConvexDistancePolar


#print axioms ConvexDistancePolar.volume_sector_smul_closedBall
#print axioms ConvexDistancePolar.rayDirection_pos_smul
#print axioms ConvexDistancePolar.volume_direction_sector_closedBall
#print axioms ConvexDistancePolar.cap_unitBall_direction_radius_le

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact independence of ray direction and radius under normalized uniform volume on the unit ball. -/
theorem unitBall_direction_radius_map_prod (c : ℝ≥0∞)
    (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0) :
    μ.map (fun x => (rayDirection x, ‖x‖)) =
      (μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖)) := by
  have hd : Measurable (rayDirection : E → E) := measurable_rayDirection
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hpair : Measurable (fun x : E => (rayDirection x, ‖x‖)) := hd.prodMk hn
  have hcut (r : ℝ) : (fun x : E => ‖x‖) ⁻¹' Iic r = closedBall (0 : E) r := by
    ext x
    simp [dist_zero_right]
  have hfactor (S : Set E) (hS : MeasurableSet S) (r : ℝ) :
      μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
        μ (rayDirection ⁻¹' S) * μ (closedBall (0 : E) r) := by
    by_cases hr : 0 < r
    · by_cases hr1 : r ≤ 1
      · have hs := cap_unitBall_direction_radius_le c S hS r hr hr1
        have hu := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ r hr hr1
        rw [← hμ] at hs hu
        simp only [preimage_univ, univ_inter, measure_univ, mul_one] at hu
        rw [hs, hu, mul_comm]
      · have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) r :=
          closedBall_subset_closedBall (le_of_not_ge hr1)
        have hball : μ (closedBall (0 : E) r) = 1 := by
          have hmass : μ (closedBall (0 : E) r) = μ univ := by
            rw [hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
              Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
          rw [hmass, measure_univ]
        have hse : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) =
            μ (rayDirection ⁻¹' S) := by
          rw [hμ, Measure.restrict_apply ((hd hS).inter isClosed_closedBall.measurableSet),
            Measure.restrict_apply (hd hS), inter_assoc, inter_eq_right.mpr hsub]
        rw [hse, hball, mul_one]
    · have hnull : μ (closedBall (0 : E) r) = 0 := by
        apply le_antisymm _ bot_le
        exact (measure_mono (closedBall_subset_closedBall (le_of_not_gt hr))).trans
          (by simpa using hzero.le)
      have hleft : μ (rayDirection ⁻¹' S ∩ closedBall (0 : E) r) = 0 :=
        le_antisymm ((measure_mono inter_subset_right).trans hnull.le) bot_le
      rw [hleft, hnull, mul_zero]
  apply Measure.ext_prod
  intro S T hS hT
  let ν := (μ.restrict (rayDirection ⁻¹' S)).map (fun x : E => ‖x‖)
  let ξ := μ (rayDirection ⁻¹' S) • μ.map (fun x : E => ‖x‖)
  have hνξ : ν = ξ := by
    apply Measure.ext_of_Iic
    intro r
    dsimp only [ν, ξ]
    rw [Measure.map_apply hn measurableSet_Iic, hcut, Measure.restrict_apply
      isClosed_closedBall.measurableSet, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hn measurableSet_Iic, hcut, inter_comm]
    exact hfactor S hS r
  have hνT := congrArg (fun m : Measure ℝ => m T) hνξ
  dsimp only [ν, ξ] at hνT
  rw [Measure.map_apply hn hT, Measure.restrict_apply (hn hT), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hn hT, inter_comm] at hνT
  rw [Measure.map_apply hpair (hS.prod hT), Measure.prod_prod,
    Measure.map_apply hd hS, Measure.map_apply hn hT]
  exact hνT

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBall_direction_radius_map_prod

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized radial marginal has the power-law CDF, including both endpoints. -/
theorem unitBall_radius_cdf (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (s : ℝ) :
    (μ.map (fun x : E => ‖x‖)) (Iic s) =
      ENNReal.ofReal ((max 0 (min 1 s)) ^ Module.finrank ℝ E) := by
  rw [Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  have hs : (fun x : E => ‖x‖) ⁻¹' Iic s = closedBall (0 : E) s := by
    ext x
    simp [dist_zero_right]
  rw [hs]
  by_cases hp : 0 < s
  · by_cases h1 : s ≤ 1
    · have hu := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ s hp h1
      rw [← hμ] at hu
      simpa [min_eq_right h1, max_eq_right hp.le] using hu
    · have hsub : closedBall (0 : E) 1 ⊆ closedBall (0 : E) s :=
        closedBall_subset_closedBall (le_of_not_ge h1)
      have hm : μ (closedBall (0 : E) s) = μ univ := by
        rw [hμ, Measure.restrict_apply isClosed_closedBall.measurableSet,
          Measure.restrict_apply_univ, inter_eq_right.mpr hsub]
      simp [hm, min_eq_left (le_of_not_ge h1)]
  · have hle : s ≤ 0 := le_of_not_gt hp
    have hnull : μ (closedBall (0 : E) s) = 0 := by
      apply le_antisymm _ bot_le
      exact (measure_mono (closedBall_subset_closedBall hle)).trans (by simpa using hzero.le)
    simp [hnull, min_eq_right (hle.trans zero_le_one), max_eq_left hle, hdim.ne']

/-- Truncating the actual ball radius law at r amounts to scaling an independent ball radius by r
and multiplying its law by r to the ambient dimension. -/
theorem unitBall_radius_truncation_smul (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    let ν := μ.map (fun x : E => ‖x‖)
    ν.restrict (Iic r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) •
      ν.map (fun t : ℝ => r * t) := by
  dsimp only
  let ν := μ.map (fun x : E => ‖x‖)
  change ν.restrict (Iic r) = _ • ν.map _
  have hCDF (s : ℝ) := unitBall_radius_cdf c μ hμ hzero hdim s
  rcases hr.eq_or_lt with rfl | hr
  · have hz : ν (Iic 0) = 0 := by
      simpa [hdim.ne'] using hCDF 0
    rw [Measure.restrict_eq_zero.mpr hz, zero_pow hdim.ne', ENNReal.ofReal_zero, zero_smul]
  · apply Measure.ext_of_Iic
    intro s
    have hi : Iic s ∩ Iic r = Iic (min s r) := by
      ext x
      simp
    have hs : (fun t : ℝ => r * t) ⁻¹' Iic s = Iic (s / r) := by
      ext t
      simp only [mem_preimage, mem_Iic]
      rw [le_div_iff₀ hr, mul_comm r t]
    have hm : Measurable (fun t : ℝ => r * t) := measurable_const.mul measurable_id
    rw [Measure.restrict_apply measurableSet_Iic, hi, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm measurableSet_Iic, hs,
      hCDF, hCDF, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow]
    have hmin : min 1 (min s r) = min s r := min_eq_right ((min_le_right _ _).trans hr1)
    have harg : max 0 (min 1 (min s r)) = r * max 0 (min 1 (s / r)) := by
      rw [hmin, mul_max_of_nonneg _ _ hr.le, mul_zero,
        mul_min_of_nonneg _ _ hr.le, mul_one, mul_div_cancel₀ _ hr.ne', min_comm]
    rw [harg]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBall_radius_cdf
#print axioms ConvexDistancePolar.unitBall_radius_truncation_smul

namespace ConvexDistancePolar
variable {A : Type*} [MeasurableSpace A]

/-- A product measure restricted by a variable radial cutoff is an actual scale mixture,
provided radial truncation is rescaling with the displayed weight. -/
theorem lintegral_radial_cutoff_scale_mixture
    (σ : Measure A) (ν : Measure ℝ) [SFinite ν]
    (ρ : A → ℝ) (hρ : Measurable ρ) (w : A → ℝ≥0∞) (hw : Measurable w)
    (hscale : ∀ u, ν.restrict (Iic (ρ u)) =
      w u • ν.map (fun t : ℝ => ρ u * t))
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : A × ℝ in {z | z.2 ≤ ρ z.1}, g z.2 ∂(σ.prod ν)) =
      ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂(σ.withDensity w) := by
  let D : Set (A × ℝ) := {z | z.2 ≤ ρ z.1}
  have hD : MeasurableSet D :=
    measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have hp : Measurable (fun z : A × ℝ => g (ρ z.1 * z.2)) :=
    hg.comp ((hρ.comp measurable_fst).mul measurable_snd)
  change (∫⁻ z in D, g z.2 ∂(σ.prod ν)) = _
  have hgD : Measurable (D.indicator (fun z : A × ℝ => g z.2)) :=
    (hg.comp measurable_snd).indicator hD
  rw [← lintegral_indicator hD, lintegral_prod _ hgD.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hp.lintegral_prod_right']
  apply lintegral_congr
  intro u
  have hi : (fun t : ℝ => D.indicator (fun z => g z.2) (u, t)) =
      (Iic (ρ u)).indicator g := by
    funext t
    by_cases h : t ≤ ρ u <;> simp [D, h]
  have hm : Measurable (fun t : ℝ => ρ u * t) := measurable_const.mul measurable_id
  rw [hi, lintegral_indicator measurableSet_Iic, hscale u, lintegral_smul_measure,
    lintegral_map hg hm, smul_eq_mul]
  rfl

end ConvexDistancePolar

#print axioms ConvexDistancePolar.lintegral_radial_cutoff_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The maximal radial segment inside a closed star body contained in the unit ball. -/
noncomputable def starRayLength (K : Set E) (u : E) : ℝ :=
  sSup (Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K})

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem starRayLength_mem (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (u : E) :
    starRayLength K u ∈ Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K} := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ∩ {t : ℝ | t • u ∈ K}) :=
    isCompact_Icc.inter_right (hK.preimage (continuous_id.smul continuous_const))
  exact hc.sSup_mem ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0⟩⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem le_starRayLength_iff (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (u : E) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ≤ starRayLength K u ↔ a • u ∈ K := by
  have hm := starRayLength_mem K hK h0 u
  constructor
  · intro h
    by_cases hp : 0 < starRayLength K u
    · have hh := hstar.smul_mem hm.2 (div_nonneg ha hp.le) ((div_le_one hp).2 h)
      rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at hh
    · have hzero : a = 0 := le_antisymm (h.trans (le_of_not_gt hp)) ha
      simpa [hzero] using h0
  · intro h
    exact le_csSup ⟨1, fun x hx => hx.1.2⟩ ⟨⟨ha, ha1⟩, h⟩

omit [FiniteDimensional ℝ E] in
theorem measurable_starRayLength (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) : Measurable (starRayLength K) := by
  apply measurable_of_Ici
  intro a
  by_cases ha : a < 0
  · have h : starRayLength K ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun u => ha.le.trans (starRayLength_mem K hK h0 u).1.1
    rw [h]
    exact MeasurableSet.univ
  · by_cases ha1 : a ≤ 1
    · have h : starRayLength K ⁻¹' Ici a = (fun u : E => a • u) ⁻¹' K := by
        ext u
        exact le_starRayLength_iff K hK h0 hstar u a (le_of_not_gt ha) ha1
      rw [h]
      exact (measurable_const.smul measurable_id) hK.measurableSet
    · have h : starRayLength K ⁻¹' Ici a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun u hu => ha1 (hu.trans (starRayLength_mem K hK h0 u).1.2)
      rw [h]
      exact MeasurableSet.empty

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem starRayLength_cutoff (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K)
    (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0 : E) 1) :
    K = {x : E | ‖x‖ ≤ starRayLength K (rayDirection x)} := by
  have hnorm (x : E) : ‖x‖ • rayDirection x = x := by
    by_cases hx : x = 0
    · simp [hx, rayDirection]
    · rw [rayDirection, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne', one_smul]
  ext x
  constructor
  · intro hx
    apply (le_starRayLength_iff K hK h0 hstar (rayDirection x) ‖x‖ (norm_nonneg x) ?_).2
    · rwa [hnorm]
    · simpa [dist_zero_right] using hsub hx
  · intro hx
    have hx' : ‖x‖ ≤ starRayLength K (rayDirection x) := hx
    have h1 : ‖x‖ ≤ 1 := hx'.trans (starRayLength_mem K hK h0 (rayDirection x)).1.2
    have hh := (le_starRayLength_iff K hK h0 hstar _ _ (norm_nonneg x) h1).1 hx'
    rwa [hnorm] at hh

/-- The radius law of unnormalized restricted ball volume on an actual closed star body
is a weighted mixture of centered ball radii. -/
theorem lintegral_starBody_radius_scale_mixture
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    (∫⁻ x in K, g ‖x‖ ∂μ) =
      ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂(σ.withDensity w) := by
  dsimp only
  let ρ := starRayLength K
  let D : Set (E × ℝ) := {z | z.2 ≤ ρ z.1}
  let f : E → E × ℝ := fun x => (rayDirection x, ‖x‖)
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hD : MeasurableSet D := measurableSet_le measurable_snd (hρ.comp measurable_fst)
  have hf : Measurable f := measurable_rayDirection.prodMk continuous_norm.measurable
  have hpre : f ⁻¹' D = K := (starRayLength_cutoff K hK h0 hstar hsub).symm
  have hj := unitBall_direction_radius_map_prod c μ hμ hzero
  have hj' : μ.map f = (μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖)) := hj
  calc
    (∫⁻ x in K, g ‖x‖ ∂μ) =
        ∫⁻ x, (g ∘ Prod.snd) (f x) ∂(μ.restrict (f ⁻¹' D)) := by rw [hpre]; rfl
    _ = ∫⁻ z, (g ∘ Prod.snd) z ∂((μ.restrict (f ⁻¹' D)).map f) :=
      (lintegral_map (hg.comp measurable_snd) hf).symm
    _ = ∫⁻ z in D, g z.2 ∂((μ.map rayDirection).prod (μ.map (fun x : E => ‖x‖))) := by
      rw [← Measure.restrict_map hf hD, hj']
      rfl
    _ = _ := lintegral_radial_cutoff_scale_mixture _ _ _ hρ _ ((hρ.pow_const _).ennreal_ofReal)
      (fun u => unitBall_radius_truncation_smul c μ hμ hzero hdim _
        (starRayLength_mem K hK h0 u).1.1 (starRayLength_mem K hK h0 u).1.2) g hg

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starRayLength_mem
#print axioms ConvexDistancePolar.le_starRayLength_iff
#print axioms ConvexDistancePolar.measurable_starRayLength
#print axioms ConvexDistancePolar.starRayLength_cutoff
#print axioms ConvexDistancePolar.lintegral_starBody_radius_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A normalized closed star body yields a probability scale mixture of the actual ball law;
its inverse-power moment is bounded by the reciprocal relative volume. -/
theorem probability_starBody_radius_scale_mixture
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hvol : μ K ≠ 0) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    let τ := (μ K)⁻¹ • σ.withDensity w
    let α := (μ K)⁻¹ • μ.restrict K
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
      (∀ g : ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ := by
  dsimp only
  let σ := μ.map rayDirection
  let ν := μ.map (fun x : E => ‖x‖)
  let ρ := starRayLength K
  let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
  let τ := (μ K)⁻¹ • σ.withDensity w
  let α := (μ K)⁻¹ • μ.restrict K
  change IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
    (∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ _
  have hτ (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g ‖x‖ ∂α) = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ := by
    dsimp only [α, τ]
    rw [lintegral_smul_measure, lintegral_smul_measure]
    exact congrArg ((μ K)⁻¹ • ·) (lintegral_starBody_radius_scale_mixture
      c μ hμ hzero hdim K hK h0 hstar hsub g hg)
  have hα : IsProbabilityMeasure α := ⟨by
    simp only [α, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hvol (measure_ne_top μ K)⟩
  let _ : IsProbabilityMeasure α := hα
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  let _ : IsProbabilityMeasure ν := hν
  have hσ : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map measurable_rayDirection.aemeasurable
  let _ : IsProbabilityMeasure σ := hσ
  have hτprob : IsProbabilityMeasure τ := ⟨by
    have h := hτ (fun _ => 1) measurable_const
    simpa only [lintegral_const, one_mul, measure_univ] using h.symm⟩
  refine ⟨hτprob, hα, hτ, ?_⟩
  have hw : Measurable w := ((measurable_starRayLength K hK h0 hstar).pow_const _).ennreal_ofReal
  have hwi : Measurable (fun u : E => (w u)⁻¹) := hw.inv
  dsimp only [τ]
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hw hwi]
  calc
    _ ≤ (μ K)⁻¹ * ∫⁻ _ : E, (1 : ℝ≥0∞) ∂σ := by
      exact mul_le_mul_right (lintegral_mono (fun u => ENNReal.mul_inv_le_one (w u))) _
    _ = (μ K)⁻¹ := by simp

end ConvexDistancePolar

#print axioms ConvexDistancePolar.probability_starBody_radius_scale_mixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual normalized star-body radius distribution agrees with the pushforward
of the product of its probability scale law and the independent unit ball radius. -/
theorem starBody_radius_map_eq_scale_product
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E)
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hvol : μ K ≠ 0) :
    let σ := μ.map rayDirection
    let ν := μ.map (fun x : E => ‖x‖)
    let ρ := starRayLength K
    let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
    let τ := (μ K)⁻¹ • σ.withDensity w
    let α := (μ K)⁻¹ • μ.restrict K
    IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
      α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : E × ℝ => ρ z.1 * z.2) ∧
      (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ ∧
      (∀ᵐ u ∂τ, 0 < ρ u ∧ ρ u ≤ 1) := by
  dsimp only
  let σ := μ.map rayDirection
  let ν := μ.map (fun x : E => ‖x‖)
  let ρ := starRayLength K
  let w := fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E)
  let τ := (μ K)⁻¹ • σ.withDensity w
  let α := (μ K)⁻¹ • μ.restrict K
  change IsProbabilityMeasure τ ∧ IsProbabilityMeasure α ∧
    α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : E × ℝ => ρ z.1 * z.2) ∧
    (∫⁻ u, (w u)⁻¹ ∂τ) ≤ (μ K)⁻¹ ∧ _
  obtain ⟨hτ, hα, hv, hcap⟩ := probability_starBody_radius_scale_mixture
    c μ hμ hzero hdim K hK h0 hstar hsub hvol
  have hνprob : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map continuous_norm.measurable.aemeasurable
  let _ : IsProbabilityMeasure ν := hνprob
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  let f : E × ℝ → ℝ := fun z => ρ z.1 * z.2
  have hf : Measurable f := (hρ.comp measurable_fst).mul measurable_snd
  refine ⟨hτ, hα, ?_, hcap, ?_⟩
  · apply Measure.ext
    intro s hs
    let g : ℝ → ℝ≥0∞ := s.indicator (fun _ => 1)
    have hg : Measurable g := measurable_const.indicator hs
    have key : (∫⁻ a, g a ∂(α.map (fun x : E => ‖x‖))) =
        ∫⁻ a, g a ∂((τ.prod ν).map f) := calc
      _ = ∫⁻ x, g ‖x‖ ∂α := lintegral_map hg hn
      _ = ∫⁻ u, ∫⁻ t, g (ρ u * t) ∂ν ∂τ := hv g hg
      _ = ∫⁻ z, g (f z) ∂(τ.prod ν) :=
        (lintegral_prod (fun z => g (f z)) (hg.comp hf).aemeasurable).symm
      _ = _ := (lintegral_map hg hf).symm
    simpa only [g, lintegral_indicator_const hs, one_mul] using key
  · have hw : Measurable w := (hρ.pow_const _).ennreal_ofReal
    have hfin : (∫⁻ u, (w u)⁻¹ ∂τ) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt hcap (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hvol)))
    filter_upwards [ae_lt_top hw.inv hfin] with u hu
    have hr := (starRayLength_mem K hK h0 u).1
    have hpos : 0 < ρ u := by
      by_contra! hz
      have hr0 : ρ u = 0 := le_antisymm hz hr.1
      simp [w, hr0, hdim.ne'] at hu
    exact ⟨hpos, hr.2⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starBody_radius_map_eq_scale_product

namespace ConvexDistancePolar
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] [NormedAddCommGroup E]

/-- The exact factorization of the second moment for a ball-radius scale mixture. -/
theorem radial_product_second_moment
    (α : Measure E) (τ : Measure A) (ν : Measure ℝ) [SFinite τ] [SFinite ν]
    (ρ : A → ℝ) (hρ : Measurable ρ) (hn : Measurable (fun x : E => ‖x‖))
    (h : α.map (fun x : E => ‖x‖) = (τ.prod ν).map (fun z : A × ℝ => ρ z.1 * z.2)) :
    (∫ x, ‖x‖ ^ 2 ∂α) = (∫ u, ρ u ^ 2 ∂τ) * ∫ t, t ^ 2 ∂ν := by
  let f : A × ℝ → ℝ := fun z => ρ z.1 * z.2
  let g : ℝ → ℝ := fun t => t ^ 2
  have hg : Measurable g := measurable_id.pow_const _
  have hf : Measurable f := (hρ.comp measurable_fst).mul measurable_snd
  calc
    _ = ∫ t, g t ∂(α.map (fun x : E => ‖x‖)) :=
      (integral_map hn.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ t, g t ∂((τ.prod ν).map f) := by rw [h]
    _ = ∫ z, g (f z) ∂(τ.prod ν) :=
      integral_map hf.aemeasurable hg.aestronglyMeasurable
    _ = _ := by simpa only [f, g, mul_pow] using
      (integral_prod_mul (μ := τ) (ν := ν) (L := ℝ) (fun u => ρ u ^ 2) (fun t => t ^ 2))

end ConvexDistancePolar

#print axioms ConvexDistancePolar.radial_product_second_moment


namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The normalized measure of a smaller concentric ball has the law of the
unit radius multiplied by its outer radius. -/
theorem normalized_subball_radius_map
    (c : ℝ≥0∞) (μ : Measure E)
    (hμ : μ = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1))
    [IsProbabilityMeasure μ] (hzero : μ ({0} : Set E) = 0)
    (hdim : 0 < Module.finrank ℝ E) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    let β := (μ (closedBall (0 : E) r))⁻¹ • μ.restrict (closedBall (0 : E) r)
    let ν := μ.map (fun x : E => ‖x‖)
    IsProbabilityMeasure β ∧ β.map (fun x : E => ‖x‖) = ν.map (fun t : ℝ => r * t) := by
  dsimp only
  let ν := μ.map (fun x : E => ‖x‖)
  let w := ENNReal.ofReal (r ^ Module.finrank ℝ E)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hz := cap_unitBall_direction_radius_le c (univ : Set E) MeasurableSet.univ r hr hr1
  rw [← hμ] at hz
  have hv : μ (closedBall (0 : E) r) = w := by
    simpa only [preimage_univ, univ_inter, measure_univ, mul_one, w] using hz
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hs : (fun x : E => ‖x‖) ⁻¹' Iic r = closedBall (0 : E) r := by
    ext x
    simp [dist_zero_right]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hv]
    exact ENNReal.inv_mul_cancel hw0 hwt
  · rw [Measure.map_smul, ← hs, ← Measure.restrict_map hn measurableSet_Iic, hs, hv,
      unitBall_radius_truncation_smul c μ hμ hzero hdim r hr.le hr1,
      smul_smul]
    simp [w, ENNReal.inv_mul_cancel hw0 hwt]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.normalized_subball_radius_map

namespace ConvexDistancePolar
variable {A : Type*} [MeasurableSpace A]

/-- Convert the extended inverse power from the geometric mixture to the real
inverse power of squared scale needed for the moment Jensen estimate. -/
theorem real_inverse_squared_scale_cap (τ : Measure A) (ρ : A → ℝ) (hρ : Measurable ρ)
    (hpos : ∀ᵐ u ∂τ, 0 < ρ u) (d : ℕ) (v : ℝ≥0∞) (hv : v ≠ 0)
    (hcap : (∫⁻ u, (ENNReal.ofReal (ρ u ^ d))⁻¹ ∂τ) ≤ v⁻¹) :
    Integrable (fun u => (ρ u ^ 2) ^ (-(d : ℝ) / 2)) τ ∧
      (∫ u, (ρ u ^ 2) ^ (-(d : ℝ) / 2) ∂τ) ≤ v.toReal⁻¹ := by
  let f := fun u => (ρ u ^ 2) ^ (-(d : ℝ) / 2)
  have hfm : Measurable f := (hρ.pow_const (2 : ℕ)).pow_const _
  have hfn : 0 ≤ᵐ[τ] f := Filter.Eventually.of_forall fun u => Real.rpow_nonneg (sq_nonneg _) _
  have heq : (fun u => ENNReal.ofReal (f u)) =ᵐ[τ]
      (fun u => (ENNReal.ofReal (ρ u ^ d))⁻¹) := by
    filter_upwards [hpos] with u hu
    have hexp : 2 * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
    dsimp only [f]
    rw [← Real.rpow_natCast_mul hu.le 2, Nat.cast_ofNat, hexp,
      Real.rpow_neg hu.le, Real.rpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hu _)]
  have hli : (∫⁻ u, ENNReal.ofReal (f u) ∂τ) ≤ v⁻¹ := (lintegral_congr_ae heq).trans_le hcap
  have hfin : v⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hv)
  constructor
  · exact ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfn).2 (hli.trans_lt hfin)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hfn hfm.aestronglyMeasurable,
      ← ENNReal.toReal_inv]
    exact ENNReal.toReal_mono hfin.ne hli

end ConvexDistancePolar

#print axioms ConvexDistancePolar.real_inverse_squared_scale_cap

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The geometric radius mixture in squared-scale form, against an independent full
point of the actual unit ball, with positive mean scale and the real inverse-moment cap. -/
theorem starBody_exists_squared_scale (K : Set E) (hK : IsClosed K)
    (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K) (hsub : K ⊆ closedBall (0 : E) 1)
    (hdim : 0 < Module.finrank ℝ E) (hvol : (unitBallProb : Measure E) K ≠ 0) :
    let η := (unitBallProb : Measure E)
    let v := η K
    let α := v⁻¹ • η.restrict K
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsProbabilityMeasure α ∧
      α.map (fun x : E => ‖x‖) =
        (ν.prod η).map (fun z : ℝ × E => Real.sqrt z.1 * ‖z.2‖) ∧
      (∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1) ∧
      Integrable (fun s : ℝ => s) ν ∧
      0 < (∫ s, s ∂ν) ∧ (∫ s, s ∂ν) ≤ 1 ∧
      Integrable (fun s : ℝ => s ^ (-(Module.finrank ℝ E : ℝ) / 2)) ν ∧
      (∫ s, s ^ (-(Module.finrank ℝ E : ℝ) / 2) ∂ν) ≤ v.toReal⁻¹ := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let c := ((volume : Measure E) (closedBall (0 : E) 1))⁻¹
  let ρ := starRayLength K
  let τ := (η K)⁻¹ • (η.map rayDirection).withDensity
    (fun u => ENNReal.ofReal (ρ u ^ Module.finrank ℝ E))
  let α := (η K)⁻¹ • η.restrict K
  let S : E → ℝ := fun u => ρ u ^ 2
  let ν := τ.map S
  let P : ℝ × E → ℝ := fun z => Real.sqrt z.1 * ‖z.2‖
  let J : E × ℝ → ℝ := fun z => ρ z.1 * z.2
  let f : ℝ → ℝ := fun s => s ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hη : η = (c • (volume : Measure E)).restrict (closedBall (0 : E) 1) := by
    simp only [η, c, unitBallProb, Measure.restrict_smul]
  obtain ⟨hτ, hα, hj, hcap, hbound⟩ := starBody_radius_map_eq_scale_product c η
    hη (unitBallProb_zero_singleton hdim) hdim K hK h0 hstar hsub hvol
  have ht : IsProbabilityMeasure τ := hτ
  have hρ : Measurable ρ := measurable_starRayLength K hK h0 hstar
  have hn : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hS : Measurable S := hρ.pow_const _
  have hP : Measurable P := (Real.continuous_sqrt.measurable.comp measurable_fst).mul
    (hn.comp measurable_snd)
  have hJ : Measurable J := (hρ.comp measurable_fst).mul measurable_snd
  let _ : IsProbabilityMeasure τ := ht
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hS.aemeasurable
  have hprod1 : ν.prod η = (τ.prod η).map (Prod.map S id) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map τ η hS measurable_id)
  have hprod2 : τ.prod (η.map (fun x : E => ‖x‖)) =
      (τ.prod η).map (Prod.map id (fun x : E => ‖x‖)) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map τ η measurable_id hn)
  have hEq : J ∘ Prod.map id (fun x : E => ‖x‖) = P ∘ Prod.map S id := by
    funext z
    change ρ z.1 * ‖z.2‖ = Real.sqrt (ρ z.1 ^ 2) * ‖z.2‖
    rw [Real.sqrt_sq (starRayLength_mem K hK h0 z.1).1.1]
  have hfinal : α.map (fun x : E => ‖x‖) = (ν.prod η).map P := calc
    _ = (τ.prod (η.map (fun x : E => ‖x‖))).map J := hj
    _ = (τ.prod η).map (J ∘ Prod.map id (fun x : E => ‖x‖)) := by
      rw [hprod2, Measure.map_map hJ (measurable_id.prodMap hn)]
    _ = (ν.prod η).map P := by
      rw [hEq, hprod1, Measure.map_map hP (hS.prodMap measurable_id)]
  have hνB : ∀ᵐ s ∂ν, s ∈ Ioc (0 : ℝ) 1 := by
    apply (ae_map_iff (μ := τ) hS.aemeasurable
      (p := fun s : ℝ => s ∈ Ioc (0 : ℝ) 1) measurableSet_Ioc).2
    exact hbound.mono fun u hu => ⟨pow_pos hu.1 _, pow_le_one₀ hu.1.le hu.2⟩
  have hνi : Integrable (fun s : ℝ => s) ν := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    exact hνB.mono fun s hs => by simpa [Real.norm_eq_abs, abs_of_pos hs.1] using hs.2
  have hνp : 0 < ∫ s, s ∂ν := by
    let _ : IsProbabilityMeasure ν := hν
    apply (integral_pos_iff_support_of_nonneg_ae (hνB.mono fun s hs => hs.1.le) hνi).2
    have hs : Function.support (fun s : ℝ => s) =ᵐ[ν] univ := by
      filter_upwards [hνB] with s hs
      apply propext
      change s ≠ 0 ↔ True
      exact iff_true_intro hs.1.ne'
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  have hνm : (∫ s, s ∂ν) ≤ 1 := by
    let _ : IsProbabilityMeasure ν := hν
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hνi (integrable_const 1) (hνB.mono fun s hs => hs.2)
  obtain ⟨hfi, hfI⟩ := real_inverse_squared_scale_cap τ ρ hρ
    (hbound.mono fun u hu => hu.1) (Module.finrank ℝ E) (η K) hvol hcap
  have hf : Measurable f := measurable_id.pow_const _
  have hfiν : Integrable f ν :=
    (integrable_map_measure hf.aestronglyMeasurable hS.aemeasurable).2 hfi
  have hfIν : (∫ s, f s ∂ν) ≤ (η K).toReal⁻¹ := by
    rw [show ν = τ.map S from rfl, integral_map hS.aemeasurable hf.aestronglyMeasurable]
    exact hfI
  exact ⟨ν, hν, hα, hfinal, hνB, hνi, hνp, hνm, hfiν, hfIν⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.starBody_exists_squared_scale

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Spatial dilation of normalized unit-ball volume gives actual normalized volume
on the centered ball with that radius. -/
theorem map_smul_unitBallProb (r : ℝ) (hr : 0 < r) :
    (unitBallProb : Measure E).map (fun x : E => r • x) =
      ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
        (volume : Measure E).restrict (closedBall (0 : E) r) := by
  let f : E → E := fun x => r • x
  have hf : Measurable f := measurable_const.smul measurable_id
  have hpre : f ⁻¹' closedBall (0 : E) r = closedBall (0 : E) 1 := by
    ext x
    simp only [f, mem_preimage, mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    calc
      r * ‖x‖ ≤ r ↔ r * ‖x‖ ≤ r * 1 := by rw [mul_one]
      _ ↔ ‖x‖ ≤ 1 := mul_le_mul_iff_right₀ hr
  have hb := Measure.addHaar_closedBall' (volume : Measure E) (0 : E) hr.le

  have hs : (volume : Measure E).map f = ENNReal.ofReal (abs (r ^ Module.finrank ℝ E)⁻¹) •
      (volume : Measure E) := Measure.map_addHaar_smul _ hr.ne'
  let a := (volume : Measure E) (closedBall (0 : E) 1)
  let w := ENNReal.ofReal (r ^ Module.finrank ℝ E)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  change (unitBallProb : Measure E).map f = _
  calc
    _ = a⁻¹ • ((volume : Measure E).restrict (f ⁻¹' closedBall (0 : E) r)).map f := by
      rw [hpre, unitBallProb, Measure.map_smul]
    _ = a⁻¹ • ((volume : Measure E).map f).restrict (closedBall (0 : E) r) := by
      rw [Measure.restrict_map hf isClosed_closedBall.measurableSet]
    _ = (a⁻¹ * w⁻¹) • (volume : Measure E).restrict (closedBall (0 : E) r) := by
      rw [hs, Measure.restrict_smul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
        ENNReal.ofReal_inv_of_pos (pow_pos hr _), smul_smul]
    _ = _ := by rw [hb, ENNReal.mul_inv (Or.inl hw0) (Or.inl hwt), mul_comm]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.map_smul_unitBallProb

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Canonical unit-ball probability is invariant under every linear isometry. -/
theorem unitBallProb_map_isometry (L : E ≃ₗᵢ[ℝ] E) :
    (unitBallProb : Measure E).map L = unitBallProb := by
  have hpre : L ⁻¹' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
    ext x
    simp [dist_zero_right]
  rw [unitBallProb, Measure.map_smul]
  congr 1
  calc
    ((volume : Measure E).restrict (closedBall (0 : E) 1)).map L =
      ((volume : Measure E).restrict (L ⁻¹' closedBall (0 : E) 1)).map L := by rw [hpre]
    _ = ((volume : Measure E).map L).restrict (closedBall (0 : E) 1) :=
      (Measure.restrict_map L.continuous.measurable isClosed_closedBall.measurableSet).symm
    _ = _ := by rw [L.measurePreserving.map_eq]

/-- The centroid of canonical unit-ball probability is its center. -/
theorem unitBallProb_centroid_zero : (∫ x : E, x ∂unitBallProb) = 0 := by
  let η := (unitBallProb : Measure E)
  have hneg : η.map (fun x : E => -x) = η := unitBallProb_map_isometry (LinearIsometryEquiv.neg ℝ)
  have hh : (∫ x : E, x ∂η) = ∫ x : E, -x ∂η := calc
    _ = ∫ x : E, x ∂η.map (fun y : E => -y) := by rw [hneg]
    _ = _ := integral_map continuous_neg.measurable.aemeasurable
      continuous_id.stronglyMeasurable.aestronglyMeasurable
  rw [integral_neg] at hh
  have h2 : (2 : ℝ) • (∫ x : E, x ∂η) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hh]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The actual normalized unit-ball law has bounded support and finite second moment. -/
theorem unitBallProb_second_moment_finite :
    Integrable (fun x : E => ‖x‖ ^ 2) (unitBallProb : Measure E) := by
  have he : ∀ᵐ x : E ∂(unitBallProb : Measure E), x ∈ closedBall (0 : E) 1 := by
    rw [unitBallProb, ← Measure.restrict_smul]
    exact ae_restrict_mem isClosed_closedBall.measurableSet
  apply Integrable.of_bound ((continuous_norm.pow 2).measurable.aestronglyMeasurable) 1
  filter_upwards [he] with x hx
  have hnorm : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hx
  change ‖(‖x‖ ^ 2 : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
  exact pow_le_one₀ (norm_nonneg x) hnorm

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_map_isometry
#print axioms ConvexDistancePolar.unitBallProb_centroid_zero
#print axioms ConvexDistancePolar.unitBallProb_second_moment_finite

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Any probability restriction supported in the closed unit ball has both finite norm moments. -/
theorem finite_moments_of_unitBall_restriction
    (η α : Measure E) [IsProbabilityMeasure α] (K : Set E) (hK : MeasurableSet K)
    (hsub : K ⊆ closedBall (0 : E) 1) (c : ℝ≥0∞) (hα : α = c • η.restrict K) :
    Integrable (fun x : E => ‖x‖) α ∧ Integrable (fun x : E => ‖x‖ ^ 2) α := by
  have he : ∀ᵐ x ∂α, x ∈ K := by
    rw [hα, ← Measure.restrict_smul]
    exact ae_restrict_mem hK
  have hn : ∀ᵐ x ∂α, ‖x‖ ≤ 1 := he.mono fun x hx => by
    simpa [dist_zero_right] using hsub hx
  constructor
  · apply Integrable.of_bound continuous_norm.measurable.aestronglyMeasurable 1
    exact hn.mono fun x hx => by simpa only [Real.norm_of_nonneg (norm_nonneg x)] using hx
  · apply Integrable.of_bound ((continuous_norm.pow 2).measurable.aestronglyMeasurable) 1
    filter_upwards [hn] with x hx
    change ‖(‖x‖ ^ 2 : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
    exact pow_le_one₀ (norm_nonneg x) hx

/-- The volume-matching squared radius for relative volume v, with both identities
needed to match the actual ball volume and apply the inverse-cap Jensen lemma. -/
theorem relative_volume_matching_scale (d : ℕ) (hd : 0 < d) (v : ℝ) (hv : 0 < v) :
    let k := v ^ (2 / (d : ℝ))
    0 < k ∧ k ^ (-(d : ℝ) / 2) = v⁻¹ ∧ (Real.sqrt k) ^ d = v := by
  dsimp only
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heta : (2 / (d : ℝ)) * (-(d : ℝ) / 2) = -1 := by field_simp
  have hvol : ((2 / (d : ℝ)) * (1 / 2 : ℝ)) * d = 1 := by field_simp
  refine ⟨Real.rpow_pos_of_pos hv _, ?_, ?_⟩
  · rw [← Real.rpow_mul hv.le, heta, Real.rpow_neg_one]
  · rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hv.le, ← mul_assoc, hvol, Real.rpow_one]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.finite_moments_of_unitBall_restriction
#print axioms ConvexDistancePolar.relative_volume_matching_scale

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a measurable subset of the unit ball its q-mass is exactly its relative volume. -/
theorem unitBallProb_apply_eq_relative_volume (K : Set E) (hK : MeasurableSet K)
    (hsub : K ⊆ closedBall (0 : E) 1) :
    (unitBallProb : Measure E) K =
      (volume : Measure E) K / (volume : Measure E) (closedBall (0 : E) 1) := by
  rw [unitBallProb, Measure.smul_apply, Measure.restrict_apply hK, inter_eq_left.mpr hsub,
    div_eq_mul_inv, smul_eq_mul, mul_comm]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_apply_eq_relative_volume

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The analytic comparison interface; the transport source only uses this assumption
and does not implement the negative-type and concavity argument. -/
def ActualRadiusComparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure η] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hα : Integrable (fun z : E => ‖z‖) α)
    (_hβ : Integrable (fun z : E => ‖z‖) β)
    (_hα₂ : Integrable (fun z : E => ‖z‖ ^ 2) α)
    (_hβ₂ : Integrable (fun z : E => ‖z‖ ^ 2) β)
    (_hαc : (∫ z : E, z ∂α) = 0)
    (_hβc : (∫ z : E, z ∂β) = 0)
    (_hd : 4 ≤ Module.finrank ℝ E)
    (_hrot : ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β)
    (_hs : ∀ᵐ s ∂ν, 0 < s) (_hsI : Integrable (fun s : ℝ => s) ν)
    (b k : ℝ) (_hb : 0 < b) (_hk : 0 < k)
    (_hInv : Integrable (fun s : ℝ => s ^ (-b)) ν)
    (_hCap : (∫ s, s ^ (-b) ∂ν) ≤ k ^ (-b))
    (e : E) (_he : ‖e‖ = 1)
    (_hLaw : α.map (fun x : E => ‖x‖) = (ν.prod η).map (fun z : ℝ × E => Real.sqrt z.1 * ‖z.2‖))
    (_hmap : β = η.map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x))
    (_hV : 0 < pairDistanceVariance η),
    pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) ≤ pairDistanceVariance α ∧
      (∫ s,s ∂ν) * pairDistanceVariance η ≤ pairDistanceVariance α ∧
      (pairDistanceVariance α = pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) →
        α = η.map (fun x : E => Real.sqrt k • x))

theorem finite_second_moment_map_positive_smul (α : Measure E) {t : ℝ} (ht : 0 < t)
    (h₂ : Integrable (fun z : E => ‖z‖ ^ 2) α) :
    Integrable (fun z : E => ‖z‖ ^ 2) (α.map (fun z : E => t • z)) := by
  have hg : Measurable (fun z : E => t • z) := (continuous_const.smul continuous_id).measurable
  apply (integrable_map_measure (by fun_prop) hg.aemeasurable).2
  change Integrable (fun z : E => ‖t • z‖ ^ 2) α
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] using h₂.const_mul (t ^ 2)

end ConvexDistancePolar
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Positive dilation of centered unit-ball probability retains centeredness,
invariance under all orthogonal maps, and finite first and second moments. -/
theorem unitBallProb_dilation_data (r : ℝ) (hr : 0 < r) :
    let β := (unitBallProb : Measure E).map (fun x : E => r • x)
    IsProbabilityMeasure β ∧
      Integrable (fun x : E => ‖x‖) β ∧ Integrable (fun x : E => ‖x‖ ^ 2) β ∧
      (∫ x : E, x ∂β) = 0 ∧
      ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let β := η.map (fun x : E => r • x)
  let f : E → E := fun x => r • x
  have hf : Measurable f := measurable_const.smul measurable_id
  have hβ : IsProbabilityMeasure β := Measure.isProbabilityMeasure_map hf.aemeasurable
  have h2β : Integrable (fun x : E => ‖x‖ ^ 2) β :=
    finite_second_moment_map_positive_smul η hr unitBallProb_second_moment_finite
  have h1β : Integrable (fun x : E => ‖x‖) β := by
    let _ : IsProbabilityMeasure β := hβ
    apply ((integrable_const (1 : ℝ)).add h2β).mono' continuous_norm.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖x‖‖ ≤ 1 + ‖x‖ ^ 2
      rw [Real.norm_of_nonneg (norm_nonneg x)]
      nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have hc : (∫ x : E, x ∂β) = 0 := calc
    _ = ∫ x : E, r • x ∂η :=
      integral_map hf.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
    _ = 0 := by rw [integral_smul, unitBallProb_centroid_zero, smul_zero]
  refine ⟨hβ,h1β,h2β,hc,?_⟩
  intro L
  have hL : Measurable L := L.continuous.measurable
  have hcomm : (L : E → E) ∘ f = f ∘ (L : E → E) := by
    funext x
    exact L.map_smul r x
  change (η.map f).map L = η.map f
  rw [Measure.map_map hL hf, hcomm, ← Measure.map_map hf hL, unitBallProb_map_isometry]

end ConvexDistancePolar


namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a centered closed star body contained in the unit ball, in dimension at
least four, the actual normalized uniform law on the equal-volume ball minimizes
the pair-distance variance. Equality forces equality of these two probability laws. -/
theorem centered_starBody_variance_ge_equalVolume_ball
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hd : 4 ≤ Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0)
    (hCompare : ActualRadiusComparison E)
    (hV : 0 < pairDistanceVariance (unitBallProb : Measure E))
    (hcenter : (∫ x : E, x ∂(((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K)) = 0) :
    let v := (unitBallProb : Measure E) K
    let r := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
    let α := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
    let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
      (volume : Measure E).restrict (closedBall (0 : E) r)
    (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
      pairDistanceVariance γ ≤ pairDistanceVariance α ∧
      (pairDistanceVariance α = pairDistanceVariance γ → α = γ) := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let v := η K
  let d := (Module.finrank ℝ E : ℝ)
  let b := d / 2
  let k := v.toReal ^ (2 / d)
  let r := v.toReal ^ (1 / d)
  let α := v⁻¹ • η.restrict K
  let α' := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
  let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
    (volume : Measure E).restrict (closedBall (0 : E) r)
  change (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
    pairDistanceVariance γ ≤ pairDistanceVariance α' ∧
    (pairDistanceVariance α' = pairDistanceVariance γ → α' = γ)
  have hdN : 0 < Module.finrank ℝ E := by omega
  have hdR : 0 < d := by
    change 0 < (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdN
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdN
  obtain ⟨hv0, hnorm⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  have hαeq : α = α' := hnorm
  have hαc : (∫ x : E, x ∂α) = 0 := by rw [hαeq]; exact hcenter
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η K)
  have hb : 0 < b := div_pos hdR zero_lt_two
  have hk : 0 < k := Real.rpow_pos_of_pos hv _
  obtain ⟨ν,hν,hα,hlaw,hs,hsI,hmpos,_,hInv,hCap⟩ :=
    starBody_exists_squared_scale K hK h0 hstar hsub hdN hv0
  let _ : IsProbabilityMeasure α := hα
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨hα1,hα2⟩ := finite_moments_of_unitBall_restriction η α K hK.measurableSet hsub v⁻¹ rfl
  let t := Real.sqrt (∫ s,s ∂ν)
  let β := η.map (fun x : E => t • x)
  obtain ⟨hβ,hβ1,hβ2,hβc,hβrot⟩ := unitBallProb_dilation_data (E := E) t (Real.sqrt_pos.mpr hmpos)
  let _ : IsProbabilityMeasure β := hβ
  have hI : Integrable (fun s : ℝ => s ^ (-b)) ν := by simpa only [b,d,neg_div] using hInv
  have hC : (∫ s, s ^ (-b) ∂ν) ≤ k ^ (-b) := by
    rw [show k ^ (-b) = v.toReal⁻¹ from by simpa only [b, d, neg_div] using
      (relative_volume_matching_scale (Module.finrank ℝ E) hdN v.toReal hv).2.1]
    simpa only [b,d,neg_div] using hCap
  obtain ⟨e,he⟩ := exists_norm_eq (E := E) (show 0 ≤ (1 : ℝ) from zero_le_one)
  obtain ⟨hbnd,_,hrigid⟩ := hCompare α β η ν
    hα1 hβ1 hα2 hβ2 hαc hβc hd hβrot (hs.mono fun _ hs' => hs'.1) hsI b k hb hk hI hC
    e he hlaw rfl hV
  have hr : Real.sqrt k = r := by
    dsimp only [k,r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    congr 1
    field_simp [hdR.ne']
  have hrpos : 0 < r := hr ▸ Real.sqrt_pos.mpr hk
  have hVolEq : (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K := by
    have hscale := (relative_volume_matching_scale (Module.finrank ℝ E) hdN v.toReal hv).2.2
    change (Real.sqrt k) ^ Module.finrank ℝ E = v.toReal at hscale
    rw [hr] at hscale
    have hvolunit : (volume : Measure E) (closedBall (0 : E) 1) ≠ 0 :=
      (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
    have hrel : η K =
        (volume : Measure E) K / (volume : Measure E) (closedBall (0 : E) 1) :=
      unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub
    rw [Measure.addHaar_closedBall' (volume : Measure E) (0 : E) hrpos.le,
      hscale, ENNReal.ofReal_toReal (measure_ne_top η K), hrel, div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel hvolunit measure_closedBall_lt_top.ne, mul_one]
  have hγ : η.map (fun x : E => Real.sqrt k • x) = γ := by
    rw [hr]
    exact map_smul_unitBallProb r hrpos
  rw [hγ, hαeq] at hbnd hrigid
  exact ⟨hVolEq,hbnd,hrigid⟩

end ConvexDistancePolar

#print axioms ConvexDistancePolar.centered_starBody_variance_ge_equalVolume_ball

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fill the centered comparison interface from the generic same-moment analysis
and positivity for the genuine reference ball. -/
theorem centeredStarComparison_of_actualRadiusComparison (hA : ActualRadiusComparison E)
    (hV : 0 < pairDistanceVariance (unitBallProb : Measure E)) :
    CenteredStarComparison E := by
  intro K hK h0 hstar hsub hd hvol hc
  exact centered_starBody_variance_ge_equalVolume_ball K hK h0 hstar hsub hd hvol hA hV hc

end ConvexDistancePolar

#print axioms ConvexDistancePolar.centeredStarComparison_of_actualRadiusComparison

set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter VarianceCut VarianceKernelAverage VarianceRegularizedAverage
open VarianceMixtureScalar RadiusLawFubini
namespace VarianceMixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev HasRadiusLaw (α η : Measure E) (ν : Measure ℝ) : Prop :=
  RadiusLawFubini.RadiusLaw α η ν

/-- The actual pair-distance variance comparison and equality rigidity
from the actual norm-product law and inverse squared-scale moment cap.
The geometric construction of that law is separate. -/
theorem pair_variance_ge_of_actual_radius_law
    (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure η] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hα : Integrable (fun z : E => ‖z‖) α)
    (hβ : Integrable (fun z : E => ‖z‖) β)
    (hα₂ : Integrable (fun z : E => ‖z‖^2) α)
    (hβ₂ : Integrable (fun z : E => ‖z‖^2) β)
    (hαc : (∫ z : E, z ∂α) = 0)
    (hβc : (∫ z : E, z ∂β) = 0)
    (hd : 4 ≤ Module.finrank ℝ E)
    (hrot : ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β)
    (hs : ∀ᵐ s ∂ν, 0 < s) (hsI : Integrable (fun s : ℝ => s) ν)
    (b k : ℝ) (hb : 0 < b) (hk : 0 < k)
    (hInv : Integrable (fun s : ℝ => s^(-b)) ν)
    (hCap : (∫ s, s^(-b) ∂ν) ≤ k^(-b))
    (e : E) (he : ‖e‖ = 1) (hLaw : HasRadiusLaw α η ν)
    (hmap : β = η.map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x))
    (hV : 0 < pairDistanceVariance η) :
    pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) ≤ pairDistanceVariance α ∧
      (∫ s,s ∂ν)*pairDistanceVariance η ≤ pairDistanceVariance α ∧
      (pairDistanceVariance α = pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) →
        α = η.map (fun x : E => Real.sqrt k • x)) := by
  let P (r : ℝ) := distancePotential β (r • e)
  let m : ℝ := ∫ s, s ∂ν
  have hm : k ≤ m := mean_ge_of_inverse_power_cap ν b k hb hk hs hsI hInv hCap
  have hmpos : 0 < m := hk.trans_le hm
  have hs0 : ∀ᵐ s ∂ν, 0 ≤ s := hs.mono fun _ h => h.le
  have hP : Continuous P := (potential_lipschitz β hβ).continuous.comp (by fun_prop)
  have hC : ConcaveOn ℝ (Ici 0) (fun s => P (Real.sqrt s)) :=
    (strictConcaveOn_kernelAverage_norm_squared_radius β hβ hd hrot e he).concaveOn
  have hrad (x : E) : distancePotential β x = P ‖x‖ := by
    apply potential_eq_of_norm_eq β hrot
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),he,mul_one]
  have hA : Integrable (fun x : E => P ‖x‖) α :=
    (integrable_distancePotential α β hα hβ).congr (Eventually.of_forall hrad)
  have hB : Integrable (fun x : E => P ‖x‖) β :=
    (integrable_distancePotential β β hβ hβ).congr (Eventually.of_forall hrad)
  have hEA : (∫ x, distancePotential β x ∂α) = ∫ x, P ‖x‖ ∂α :=
    integral_congr_ae (Eventually.of_forall hrad)
  have hEB : (∫ x, distancePotential β x ∂β) = ∫ x, P ‖x‖ ∂β :=
    integral_congr_ae (Eventually.of_forall hrad)
  have hBself : (∫ x, P ‖x‖ ∂β) = innerSpaceMean β β :=
    hEB.symm.trans (potential_integral β β hβ hβ)
  have hNeg := distance_mean_deficit α β hα hβ
  rw [hEA,potential_integral β β hβ hβ] at hNeg
  have hNegS (hne : α ≠ β) := distance_mean_deficit_strict α β hα hβ hne
  have hNegS' : α ≠ β → innerSpaceMean α α - innerSpaceMean β β <
      2*((∫ x, P ‖x‖ ∂α)-innerSpaceMean β β) := by
    intro hn
    have h := hNegS hn
    rwa [hEA,potential_integral β β hβ hβ] at h
  have hmA : 0 ≤ innerSpaceMean α α := integral_nonneg fun _ => norm_nonneg _
  have hmapmeas : Measurable (fun x : E => Real.sqrt m • x) := by fun_prop
  have hβQ : (∫ x, ‖x‖^2 ∂β) = m*(∫ x, ‖x‖^2 ∂η) := by
    rw [hmap,integral_map hmapmeas.aemeasurable (by fun_prop)]
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hmpos.le]
    rw [integral_const_mul]
  have hQ : (∫ x, ‖x‖^2 ∂α) = ∫ x, ‖x‖^2 ∂β :=
    (RadiusLawFubini.radial_law_second_moment α η ν hs0 hLaw).trans hβQ.symm
  obtain ⟨hO,hStrict⟩ := RadialPotentialComparison.centered_objective_compare
    α β η ν hLaw hs0 hsI P hP hC hA hB hmap
    (innerSpaceMean α α) (innerSpaceMean β β) (∫ x, ‖x‖^2 ∂β) hmA hBself hNeg hNegS'
  have hobjA := centered_objective_eq_pair_variance α hα hα₂ hαc
  have hobjB := centered_objective_eq_pair_variance β hβ hβ₂ hβc
  change centeredVarianceObj β ≤ 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 at hO
  rw [← hQ] at hO
  change centeredVarianceObj β ≤ centeredVarianceObj α at hO
  rw [hobjA,hobjB] at hO
  have hO' : pairDistanceVariance β ≤ pairDistanceVariance α := hO
  have hStrict' : α ≠ β → pairDistanceVariance β < pairDistanceVariance α := by
    intro hn
    have h := hStrict hn
    change centeredVarianceObj β < 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 at h
    rw [← hQ] at h
    change centeredVarianceObj β < centeredVarianceObj α at h
    rwa [hobjA,hobjB] at h
  have hscale : pairDistanceVariance β = m*pairDistanceVariance η := by
    rw [hmap,pairDistanceVariance_map_positive_smul η (Real.sqrt_pos.2 hmpos),Real.sq_sqrt hmpos.le]
  have hkScale : pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) =
      k*pairDistanceVariance η := by
    rw [pairDistanceVariance_map_positive_smul η (Real.sqrt_pos.2 hk),Real.sq_sqrt hk.le]
  rw [hscale] at hO'
  refine ⟨?_,hO',?_⟩
  · rw [hkScale]
    exact (mul_le_mul_of_nonneg_right hm hV.le).trans hO'
  · intro heq
    have hmk : m = k := by
      rw [hkScale] at heq
      exact le_antisymm ((mul_le_mul_iff_left₀ hV).mp (hO'.trans_eq heq)) hm
    have hβeq : β = η.map (fun x : E => Real.sqrt k • x) := by
      calc
        _ = η.map (fun x : E => Real.sqrt m • x) := hmap
        _ = _ := by rw [hmk]
    by_contra! hn
    have hs := hStrict' (by simpa only [hβeq] using hn)
    rw [hβeq,heq] at hs
    exact (lt_irrefl _) hs

#print axioms pair_variance_ge_of_actual_radius_law
end VarianceMixture

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unitBallProb_positive_pairVariance [Nontrivial E] :
    0 < pairDistanceVariance (unitBallProb : Measure E) := by
  let η := (unitBallProb : Measure E)
  let c := ((volume : Measure E) (closedBall (0 : E) 1))⁻¹
  have hη : VarianceCut.CenteredCappedLaw c η := by
    refine ⟨inferInstance, ?_, unitBallProb_second_moment_finite, unitBallProb_centroid_zero⟩
    change (unitBallProb : Measure E) ≤ c • volume
    rw [unitBallProb, ← Measure.restrict_smul]
    exact Measure.restrict_le_self
  obtain ⟨κ,hκ,hco⟩ := VarianceCut.uniform_centered_mean_coercivity (E := E)
  have hm := VarianceCut.innerSpaceMean_pos_of_centeredCappedLaw hη
  exact (mul_pos hκ (pow_pos hm 2)).trans_le (hco hη)

theorem actualRadiusComparison_from_root : ActualRadiusComparison E :=
  VarianceMixture.pair_variance_ge_of_actual_radius_law

/-- The centered equal-volume ball minimizes actual pair-distance variance
among all finite positive-volume convex sets, uniquely up to volume-null sets. -/
theorem actual_convex_finiteVolume_variance_ge_centroid_ball
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 4 ≤ Module.finrank ℝ E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      VarianceCut.pairDistanceVariance (normalizedVolume (closedBall a t)) ≤
        VarianceCut.pairDistanceVariance (normalizedVolume K) ∧
      (VarianceCut.pairDistanceVariance (normalizedVolume K) =
        VarianceCut.pairDistanceVariance (normalizedVolume (closedBall a t)) →
        K =ᵐ[(volume : Measure E)] closedBall a t) := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hV : 0 < pairDistanceVariance (unitBallProb : Measure E) := unitBallProb_positive_pairVariance
  exact convex_finiteVolume_variance_ge_centroid_ball K hConv hvol hfin hd
    (centeredStarComparison_of_actualRadiusComparison actualRadiusComparison_from_root hV)

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_positive_pairVariance
#print axioms ConvexDistancePolar.actualRadiusComparison_from_root
#print axioms ConvexDistancePolar.actual_convex_finiteVolume_variance_ge_centroid_ball
