import GeFiveAll
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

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
open VarianceCut
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unitBallProb_centered_capped :
    CenteredCappedLaw (((volume : Measure E) (closedBall (0 : E) 1))⁻¹) (unitBallProb : Measure E) := by
  refine ⟨inferInstance, ?_, unitBallProb_second_moment_finite, unitBallProb_centroid_zero⟩
  rw [unitBallProb, ← Measure.restrict_smul]
  exact Measure.restrict_le_self

/-- The closed-ball normalization is the same probability law used by the
existing five-dimensional comparison modules. -/
theorem unitBallProb_eq_existing_unitBallLaw [Nontrivial E] :
    (unitBallProb : Measure E) = VarianceDGeFive.unitBallLaw E := by
  rw [unitBallProb, VarianceDGeFive.unit_ball_law_as_closed_restrict, Measure.restrict_smul,
    VarianceDGeFive.unitCap, Measure.addHaar_closedBall_eq_addHaar_ball]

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
  have he : CenteredCappedLaw _ η := unitBallProb_centered_capped
  let f : E → E := fun x => r • x
  have hf : Measurable f := measurable_const.smul measurable_id
  have hβ : IsProbabilityMeasure β := Measure.isProbabilityMeasure_map hf.aemeasurable
  have h2β : Integrable (fun x : E => ‖x‖ ^ 2) β :=
    finite_second_moment_map_positive_smul η hr he.h₂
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
    _ = 0 := by rw [integral_smul, he.centered, smul_zero]
  refine ⟨hβ,h1β,h2β,hc,?_⟩
  intro L
  have hL : Measurable L := L.continuous.measurable
  have hcomm : (L : E → E) ∘ f = f ∘ (L : E → E) := by
    funext x
    exact L.map_smul r x
  change (η.map f).map L = η.map f
  rw [Measure.map_map hL hf, hcomm, ← Measure.map_map hf hL, unitBallProb_map_isometry]

end ConvexDistancePolar

#print axioms ConvexDistancePolar.unitBallProb_centered_capped
#print axioms ConvexDistancePolar.unitBallProb_eq_existing_unitBallLaw
#print axioms ConvexDistancePolar.unitBallProb_dilation_data
