/- SPDX-License-Identifier: MIT -/
import Stein28RankTransport

open MeasureTheory Set
open scoped ENNReal NNReal
namespace DistanceVarianceGini

/-- The two explicit rank-coupling costs give a quantitative deficit above
the optimum for any finite-second-moment measurable region of length v. -/
theorem line_uniform_rank_transport {v : ℝ} (hv : 0 < v) {S : Set ℝ}
    (hvol : volume S = ENNReal.ofReal v)
    (h2 : MemLp (id : ℝ → ℝ) 2 (uniformLine v S)) :
    let q := rankQuantile (uniformLine v S)
    let m := ∫ u, q u ∂ranks
    let g := fun u ↦ q u-m-v*(u-1/2)
    v^2/18 + (v/3)*(∫ u, |g u| ∂ranks) + (2/3)*(∫ u, (g u)^2 ∂ranks)
       ≤ lineDistanceVariance (uniformLine v S) := by
  let L : ℝ≥0 := ⟨v⁻¹, (inv_pos.mpr hv).le⟩
  have hL : 0 < L := inv_pos.mpr hv
  have hcoe : (L:ℝ≥0∞) = ENNReal.ofReal v⁻¹ :=
    (ENNReal.ofReal_coe_nnreal (p := L)).symm
  have ha : ((L:ℝ)⁻¹)=v := inv_inv v
  let μ := uniformLine v S
  let : IsProbabilityMeasure μ := ⟨by
    change ((ENNReal.ofReal v⁻¹) • volume.restrict S) univ = 1
    rw [Measure.smul_apply,Measure.restrict_apply_univ,hvol,smul_eq_mul, ← ENNReal.ofReal_mul (inv_pos.mpr hv).le,
      inv_mul_cancel₀ hv.ne', ENNReal.ofReal_one]⟩
  have hcap : μ ≤ (L:ℝ≥0∞) • volume := by
    rw [hcoe]
    apply Measure.le_iff'.2
    intro T
    change (ENNReal.ofReal v⁻¹ • volume.restrict S) T ≤ (ENNReal.ofReal v⁻¹ • volume) T
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (ENNReal.mul_le_mul_iff_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hv))) ENNReal.ofReal_ne_top).2
      ((Measure.restrict_le_self : (volume : Measure ℝ).restrict S ≤ volume) T)
  have h := lineVariance_cap_rank_transport μ L hL hcap h2
  dsimp only at h
  rw [ha] at h
  exact h

end DistanceVarianceGini
#print axioms DistanceVarianceGini.line_uniform_rank_transport
