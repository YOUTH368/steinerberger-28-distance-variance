/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Set Filter Metric
open scoped Topology

namespace SharpVarianceLocal

/-- An ordinary derivative at radius one supplies a uniform linearization
in the variable radius-squared, with slope one half of the radial derivative.
The bound includes the radius-one point, not just divided differences. -/
theorem squaredRadiusPotential_linearization
    {u : ℝ→ℝ} {l ε : ℝ} (hu : HasDerivAt u l 1) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, |t-1|<δ →
      |u t-u 1-(l/2)*(t^2-1)| ≤ ε * |t^2-1| := by
  have hden : Tendsto (fun t : ℝ => t+1) (𝓝[≠] (1:ℝ)) (𝓝 2) := by
    have h : Tendsto (fun t : ℝ => t+1) (𝓝 (1:ℝ)) (𝓝 (1+1)) :=
      tendsto_id.add tendsto_const_nhds
    rw [show (2:ℝ)=1+1 by norm_num]
    exact h.mono_left nhdsWithin_le_nhds
  have hSlope := hu.tendsto_slope.div hden (by norm_num : (2:ℝ)≠0)
  have ht : Tendsto (fun t : ℝ => (u t-u 1)/(t^2-1))
      (𝓝[≠] (1:ℝ)) (𝓝 (l/2)) := by
    apply hSlope.congr'
    exact Eventually.of_forall fun t => by
      change slope u 1 t/(t+1) = (u t-u 1)/(t^2-1)
      rw [slope_def_field,div_div,show (t-1)*(t+1)=t^2-1 by ring]
  obtain ⟨δ,hδ,hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht ε hε
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro t htδ
  by_cases ht1 : t=1
  · rw [ht1]; simp
  have htδ₁ := htδ.trans_le (min_le_left δ 1)
  have htnear := htδ.trans_le (min_le_right δ 1)
  have ht₂ : t+1≠0 := by
    have h := (abs_lt.mp htnear).1
    intro he; linarith
  have htSq : t^2-1≠0 := by
    rw [← show (t-1)*(t+1)=t^2-1 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ht1) ht₂
  have hh := hbound (x:=t) (by simpa using ht1) (by simpa only [Real.dist_eq] using htδ₁)
  have hh' : |(u t-u 1)/(t^2-1)-l/2|<ε := by simpa only [Real.dist_eq] using hh
  have he : u t-u 1-(l/2)*(t^2-1) =
      (((u t-u 1)/(t^2-1))-l/2)*(t^2-1) := by field_simp
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right hh'.le (abs_nonneg _)

#print axioms squaredRadiusPotential_linearization
end SharpVarianceLocal
