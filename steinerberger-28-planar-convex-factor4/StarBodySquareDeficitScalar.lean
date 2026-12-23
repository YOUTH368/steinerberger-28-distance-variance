/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set MeasureTheory
namespace ConvexDistancePolar

/-- For a bounded volume-coordinate variable, its squared-moment deficit
is at least four times the square of the missing amount below its mean.
This is the exact L¹-to-L² estimate for the planar radial volume law. -/
theorem bounded_square_moment_missing_deficit {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (g : A → ℝ)
    (hg : Measurable g) (hb : ∀ u, g u ∈ Icc 0 1) :
    let v := ∫ u, g u ∂σ
    4 * (v - ∫ u, min (g u) v ∂σ)^2 ≤ (∫ u, g u^2 ∂σ) - v^2 := by
  dsimp only
  let v := ∫ u, g u ∂σ
  have hgI : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (hb u).1]
      exact (hb u).2)
  have hv0 : 0 ≤ v := integral_nonneg fun u => (hb u).1
  have hv1 : v ≤ 1 := by
    have h := integral_mono hgI (integrable_const (1:ℝ)) fun u => (hb u).2
    simpa [v] using h
  have hg2I : Integrable (fun u => g u^2) σ := Integrable.of_bound
    (hg.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hb u).1 (hb u).2)
  have hmI : Integrable (fun u => min (g u) v) σ := Integrable.of_bound
    (hg.min measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (le_min (hb u).1 hv0)]
      exact (min_le_left _ _).trans (hb u).2)
  let a (u : A) := |g u-v|
  have haI : Integrable a σ := (hgI.sub (integrable_const v)).abs
  have ha2I : Integrable (fun u => a u^2) σ := Integrable.of_bound
    ((continuous_abs.measurable.comp (hg.sub (measurable_const (a := v)))).pow_const 2).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun u => by
      have hu := hb u
      have ha : |g u-v| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (abs_nonneg _) ha)
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun u => show a u ∈ Ici 0 from mem_Ici.mpr (abs_nonneg _)))
    haI ha2I
  change (∫ u, a u ∂σ)^2 ≤ ∫ u, a u^2 ∂σ at hJ
  have heq : a = fun u => g u + v - 2*min (g u) v := by
    funext u
    unfold a
    by_cases h : g u ≤ v
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' : v ≤ g u := le_of_not_ge h
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  have haEq : (∫ u, a u ∂σ) = 2*(v - ∫ u, min (g u) v ∂σ) := by
    rw [heq]
    change (∫ u, ((g + (fun _ : A => v)) : A → ℝ) u - (fun u => 2*min (g u) v) u ∂σ) = _
    rw [integral_sub (hgI.add (integrable_const v)) (hmI.const_mul 2)]
    change (∫ u, g u + v ∂σ) - (∫ u, 2*min (g u) v ∂σ) = _
    rw [integral_add hgI (integrable_const v), integral_const_mul, integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change v+v-2*(∫ u, min (g u) v ∂σ) = _
    ring
  have heq2 : (fun u => a u^2) = fun u => g u^2 - (2*v)*g u + v^2 := by
    funext u
    unfold a
    rw [sq_abs]
    ring
  have ha2Eq : (∫ u, a u^2 ∂σ) = (∫ u, g u^2 ∂σ)-v^2 := by
    rw [heq2]
    change (∫ u, ((fun u => g u^2) - fun u => (2*v)*g u) u + v^2 ∂σ) = _
    rw [integral_add (hg2I.sub (hgI.const_mul (2*v))) (integrable_const (v^2))]
    change (∫ u, g u^2 - (2*v)*g u ∂σ) + (∫ _ : A, v^2 ∂σ) = _
    rw [integral_sub hg2I (hgI.const_mul (2*v)), integral_const_mul, integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change (∫ u, g u^2 ∂σ) - (2*v)*v + v^2 = _
    ring
  rw [haEq,ha2Eq] at hJ
  change 4 * (v - ∫ u, min (g u) v ∂σ)^2 ≤ (∫ u, g u^2 ∂σ) - v^2
  nlinarith only [hJ]

#print axioms bounded_square_moment_missing_deficit
end ConvexDistancePolar
