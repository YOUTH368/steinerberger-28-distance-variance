import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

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
