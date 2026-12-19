/- SPDX-License-Identifier: MIT -/
import Base

open MeasureTheory Set
open scoped ENNReal NNReal
namespace DistanceVarianceGini

/-- Mean absolute centered displacement is at most the mean pairwise displacement. -/
theorem rank_abs_le_gini {g : ℝ → ℝ} (hg : Integrable g ranks)
    (hgm : ∫ u, g u ∂ranks = 0)
    (hmono : MonotoneOn g (Ioo (0:ℝ) 1)) :
    (∫ u, |g u| ∂ranks) ≤ 2 * (∫ u, (2*u-1)*g u ∂ranks) := by
  have hi : Integrable (fun uv : ℝ × ℝ ↦ |g uv.1 - g uv.2|) (ranks.prod ranks) :=
    ((hg.comp_fst ranks).sub (hg.comp_snd ranks)).abs
  rw [← gini_rank_identity hg hmono]
  refine integral_mono_ae hg.abs hi.integral_prod_left (ae_of_all _ fun u ↦ ?_)
  have h := norm_integral_le_integral_norm (μ := ranks) (fun v ↦ g u - g v)
  simp only [Real.norm_eq_abs] at h
  rw [integral_sub (integrable_const _) hg, integral_const, hgm] at h
  simpa using h

/-- The rank-coupled variance deficit controls both absolute and squared
displacement from a uniform interval with the same mean. -/
theorem rankVariance_linear_quadratic {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : MemLp g 2 ranks) (hgm : ∫ u, g u ∂ranks = 0)
    (hmono : MonotoneOn g (Ioo (0:ℝ) 1)) :
    a^2/18 + (a/3)*(∫ u, |g u| ∂ranks) + (2/3)*(∫ u, (g u)^2 ∂ranks) ≤
      rankDistanceVariance (fun u ↦ a*(u-1/2)+g u) := by
  have h := rank_abs_le_gini (hg.integrable (by norm_num)) hgm hmono
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ a/3 by positivity)
  have hv := rankVariance_quantitative ha hg hgm hmono
  linarith

/-- For an actual capped probability law on the line, the same uniform ranks
couple its quantile to the centered length-a interval. The variance excess
dominates the resulting first and second displacement integrals. -/
theorem lineVariance_cap_rank_transport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ≥0) (hL : 0 < L) (hcap : μ ≤ (L:ℝ≥0∞) • volume)
    (h2 : MemLp (id : ℝ → ℝ) 2 μ) :
    let a := (L:ℝ)⁻¹
    let q := rankQuantile μ
    let m := ∫ u, q u ∂ranks
    let g := fun u ↦ q u-m-a*(u-1/2)
    a^2/18 + (a/3)*(∫ u, |g u| ∂ranks) + (2/3)*(∫ u, (g u)^2 ∂ranks)
       ≤ lineDistanceVariance μ := by
  let a : ℝ := (L:ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (show 0 < (L:ℝ) from hL)
  let q := rankQuantile μ
  have hm : Measurable q := rankQuantile_measurable μ
  have hmu : Measure.map q ranks = μ := rankQuantile_pushforward μ
  have hq : MemLp q 2 ranks := by
    have h := h2
    rw [← hmu] at h
    exact h.comp_of_map hm.aemeasurable
  let m := ∫ u, q u ∂ranks
  let g : ℝ → ℝ := fun u ↦ q u-m-a*(u-1/2)
  have hp : MemLp (fun u : ℝ ↦ u-1/2) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hpa : MemLp (fun u : ℝ ↦ a*(u-1/2)) 2 ranks := hp.const_mul a
  have hcenter : MemLp (fun u ↦ q u - m) 2 ranks := hq.sub (memLp_const m)
  have hg : MemLp g 2 ranks := hcenter.sub hpa
  have hgm : ∫ u, g u ∂ranks = 0 := by
    change (∫ u, (fun x ↦ q x-m) u-(fun x : ℝ ↦ a*(x-1/2)) u ∂ranks) = _
    rw [integral_sub (hcenter.integrable (by norm_num)) (hpa.integrable (by norm_num)),
      integral_const_mul,rank_integral_center,
      integral_sub (hq.integrable (by norm_num)) (integrable_const m)]
    simp [m]
  have hgm' : MonotoneOn g (Ioo (0:ℝ) 1) := by
    intro u hu v hv huv
    have h := rankQuantile_gap_of_cdf_lipschitz μ (lipschitz_cdf_of_cap μ L hcap) hu hv huv
    change (L:ℝ)*q u-u ≤ (L:ℝ)*q v-v at h
    have hae : a*(L:ℝ)=1 := inv_mul_cancel₀ (by positivity)
    have H := mul_le_mul_of_nonneg_left h ha.le
    dsimp [g]
    nlinarith [show a*((L:ℝ)*q u) = q u by rw [← mul_assoc,hae,one_mul],
      show a*((L:ℝ)*q v) = q v by rw [← mul_assoc,hae,one_mul]]
  have hv := rankVariance_linear_quadratic ha.le hg hgm hgm'
  have he : (fun u ↦ a*(u-1/2)+g u) = fun u ↦ q u-m := by
    funext u
    dsimp [g]
    ring
  rw [he,rankVariance_sub_const,← rankVariance_map q hm,hmu] at hv
  exact hv

end DistanceVarianceGini
#print axioms DistanceVarianceGini.rank_abs_le_gini
#print axioms DistanceVarianceGini.rankVariance_linear_quadratic
#print axioms DistanceVarianceGini.lineVariance_cap_rank_transport
