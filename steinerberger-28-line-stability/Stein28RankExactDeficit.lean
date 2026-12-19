/- SPDX-License-Identifier: MIT -/
import Base

open MeasureTheory Set
namespace DistanceVarianceGini

theorem rankVariance_exact_deficit {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : MemLp g 2 ranks) (hgm : ∫ u, g u ∂ranks = 0)
    (hmono : MonotoneOn g (Ioo (0:ℝ) 1)) :
    let W := ∫ u, (2*u-1)*g u ∂ranks
    let V := ∫ u, (g u)^2 ∂ranks
    rankDistanceVariance (fun u ↦ a*(u-1/2)+g u) =
      a^2/18 + (2*a/3)*W + 2*V - 4*W^2 := by
  let q : ℝ → ℝ := fun u ↦ a*(u-1/2)+g u
  let W := ∫ u, (2*u-1)*g u ∂ranks
  let V := ∫ u, (g u)^2 ∂ranks
  have hp : MemLp (fun u : ℝ ↦ u-1/2) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hpa : MemLp (fun u : ℝ ↦ a*(u-1/2)) 2 ranks := hp.const_mul a
  have hq : MemLp q 2 ranks := hpa.add hg
  have hgi : Integrable g ranks := hg.integrable (by norm_num)
  have hqi : Integrable q ranks := hq.integrable (by norm_num)
  have hqm : ∫ u, q u ∂ranks = 0 := by
    change (∫ u, (fun x : ℝ ↦ a*(x-1/2)) u + g u ∂ranks) = _
    rw [integral_add (hpa.integrable (by norm_num)) hgi,integral_const_mul,rank_integral_center,hgm]
    ring
  have hqmono : MonotoneOn q (Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) ha)
      (hmono hx hy hxy)
  have hk : MemLp (fun u : ℝ ↦ 2*u-1) 2 ranks := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    exact Continuous.integrableOn_Ioc (by fun_prop)
  have hgs : Integrable (fun u ↦ (g u)^2) ranks :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hps : Integrable (fun u : ℝ ↦ (u-1/2)^2) ranks :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).1 hp
  have hki : Integrable (fun u ↦ (2*u-1)*g u) ranks := by
    exact hk.integrable_mul hg
  have hqs : (∫ u,(q u)^2 ∂ranks) = a^2/12 + a*W+V := by
    have he : (fun u ↦ (q u)^2) =
        fun u ↦ a^2 * (u-1/2)^2 + a*((2*u-1)*g u) + (g u)^2 := by
      funext u
      dsimp [q]
      ring
    have hplus : Integrable (fun u ↦ a^2*(u-1/2)^2 + a*((2*u-1)*g u)) ranks := by
      change Integrable ((fun u : ℝ ↦ a^2*(u-1/2)^2) + fun u ↦ a*((2*u-1)*g u)) ranks
      exact (hps.const_mul (a^2)).add (hki.const_mul a)
    rw [he,integral_add hplus hgs,
      integral_add (hps.const_mul _) (hki.const_mul _),
      integral_const_mul,integral_const_mul,rank_integral_center_sq]
    dsimp [W,V]
    ring
  have hqW : (∫ u,(2*u-1)*q u ∂ranks) = a/6 + W := by
    have he : (fun u ↦ (2*u-1)*q u) = fun u ↦ (2*a)*(u-1/2)^2 + (2*u-1)*g u := by
      funext u
      dsimp [q]
      ring
    rw [he,integral_add (hps.const_mul _) hki,
      integral_const_mul,rank_integral_center_sq]
    dsimp [W]
    ring
  change rankDistanceVariance q = a^2/18 + (2*a/3)*W + 2*V - 4*W^2
  unfold rankDistanceVariance
  rw [integral_pair_sq hq, hqm, hqs, gini_rank_identity hqi hqmono, hqW]
  ring

end DistanceVarianceGini
#print axioms DistanceVarianceGini.rankVariance_exact_deficit
