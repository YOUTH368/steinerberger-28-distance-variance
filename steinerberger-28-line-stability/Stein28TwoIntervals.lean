/- SPDX-License-Identifier: MIT -/
import Stein28RankExactDeficit

open MeasureTheory Set
namespace DistanceVarianceGini

noncomputable def twoIntervalResidual (h u : ℝ) := if u ≤ 1/2 then -h else h

theorem twoIntervalResidual_mono {h : ℝ} (hh : 0 ≤ h) :
    Monotone (twoIntervalResidual h) := by
  intro x y hxy
  unfold twoIntervalResidual
  split_ifs with hx hy hy
  · exact le_rfl
  · linarith
  · exact False.elim (hx (hxy.trans hy))
  · exact le_rfl

theorem twoIntervalResidual_measurable (h : ℝ) : Measurable (twoIntervalResidual h) := by
  unfold twoIntervalResidual
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem twoIntervalResidual_indicator (h : ℝ) :
    twoIntervalResidual h = fun u ↦ h - (Iic (1/2:ℝ)).indicator (fun _ ↦ 2*h) u := by
  funext u
  by_cases hu : u ≤ (1/2:ℝ)
  · simp only [twoIntervalResidual, if_pos hu, Set.indicator_of_mem (Set.mem_Iic.2 hu)]
    ring
  · simp only [twoIntervalResidual, if_neg hu, Set.indicator_of_notMem (fun hx ↦ hu (Set.mem_Iic.1 hx)), sub_zero]

private theorem ranks_restrict_half :
    ranks.restrict (Iic (1/2:ℝ)) = volume.restrict (Ioc (0:ℝ) (1/2)) := by
  rw [ranks, Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_Iic, mem_Ioc]
  constructor
  · intro ⟨hx,hx'⟩
    exact ⟨hx'.1,hx⟩
  · intro ⟨hx,hx'⟩
    exact ⟨hx',hx,hx'.trans (by norm_num)⟩

theorem twoIntervalResidual_mean (h : ℝ) : ∫ u, twoIntervalResidual h u ∂ranks = 0 := by
  rw [twoIntervalResidual_indicator, integral_sub (integrable_const _)
    ((integrable_const _).indicator measurableSet_Iic), integral_indicator measurableSet_Iic,
    ranks_restrict_half, integral_const, integral_const]
  simp [Measure.real, Real.volume_Ioc]

theorem twoIntervalResidual_l1 {h : ℝ} (hh : 0 ≤ h) :
    ∫ u, |twoIntervalResidual h u| ∂ranks = h := by
  have he : (fun u ↦ |twoIntervalResidual h u|) = fun _ ↦ h := by
    funext u
    unfold twoIntervalResidual
    split <;> simp [abs_of_nonneg hh]
  rw [he]
  simp

theorem twoIntervalResidual_l2 (h : ℝ) :
    ∫ u, (twoIntervalResidual h u)^2 ∂ranks = h^2 := by
  have he : (fun u ↦ (twoIntervalResidual h u)^2) = fun _ ↦ h^2 := by
    funext u
    unfold twoIntervalResidual
    split <;> ring
  rw [he]
  simp

theorem twoIntervalResidual_memLp (h : ℝ) : MemLp (twoIntervalResidual h) 2 ranks := by
  apply (memLp_two_iff_integrable_sq (twoIntervalResidual_measurable h).aestronglyMeasurable).2
  have he : (fun u ↦ (twoIntervalResidual h u)^2) = fun _ ↦ h^2 := by
    funext u
    unfold twoIntervalResidual
    split <;> ring
  rw [he]
  exact integrable_const _

private theorem rank_kernel_integrable : Integrable (fun u : ℝ ↦ 2*u-1) ranks := by
  unfold ranks
  exact Continuous.integrableOn_Ioc (by fun_prop)

private theorem rank_kernel_half :
    (∫ u : ℝ in Ioc 0 (1/2), (2*u-1)) = -(1/4) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/2),
    intervalIntegral.integral_sub ((show Continuous (fun u : ℝ ↦ 2*u) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun _ : ℝ ↦ (1:ℝ)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num

theorem twoIntervalResidual_kernel (h : ℝ) :
    ∫ u, (2*u-1)*twoIntervalResidual h u ∂ranks = h/2 := by
  have hj : (fun u ↦ (2*u-1)*twoIntervalResidual h u) =
      fun u ↦ h*(2*u-1) - (Iic (1/2:ℝ)).indicator (fun v ↦ 2*h*(2*v-1)) u := by
    funext u
    by_cases hu : u ≤ (1/2:ℝ)
    · simp only [twoIntervalResidual, if_pos hu, Set.indicator_of_mem (Set.mem_Iic.2 hu)]
      ring
    · simp only [twoIntervalResidual, if_neg hu, Set.indicator_of_notMem (fun hx ↦ hu (Set.mem_Iic.1 hx)),
        sub_zero]
      ring
  rw [hj,integral_sub (rank_kernel_integrable.const_mul _)
    ((rank_kernel_integrable.const_mul _).indicator measurableSet_Iic),
    integral_const_mul, integral_indicator measurableSet_Iic,
    ranks_restrict_half, integral_const_mul, rank_kernel_half]
  have hv : (∫ u, (2*u-1) ∂ranks) = 0 := by
    have hh : (fun u : ℝ ↦ 2*u-1) = fun u ↦ 2*(u-1/2) := by funext u; ring
    rw [hh,integral_const_mul,rank_integral_center]
    ring
  rw [hv]
  ring

theorem twoInterval_rank_exact {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    rankDistanceVariance (fun u ↦ a*(u-1/2)+twoIntervalResidual h u) =
      a^2/18 + a*h/3 + h^2 := by
  have H := rankVariance_exact_deficit ha (twoIntervalResidual_memLp h)
    (twoIntervalResidual_mean h) ((twoIntervalResidual_mono hh).monotoneOn _)
  dsimp only at H
  rw [twoIntervalResidual_kernel, twoIntervalResidual_l2] at H
  rw [H]
  ring

/-- Even discarding the quadratic term, the linear coefficient in the
rank-transport inequality cannot be increased. -/
theorem linear_rank_coefficient_sharp {a k : ℝ} (ha : 0 < a) (hk : a/3 < k) :
    ∃ h > 0, rankDistanceVariance (fun u ↦ a*(u-1/2)+twoIntervalResidual h u) <
      a^2/18 + k*(∫ u, |twoIntervalResidual h u| ∂ranks) := by
  let h := (k-a/3)/2
  have hp : 0 < h := by dsimp [h]; linarith
  refine ⟨h,hp,?_⟩
  rw [twoInterval_rank_exact ha.le hp.le, twoIntervalResidual_l1 hp.le]
  have hw : 0 < k-a/3-h := by dsimp [h]; linarith
  nlinarith [mul_pos hp hw]

end DistanceVarianceGini
#print axioms DistanceVarianceGini.twoInterval_rank_exact
#print axioms DistanceVarianceGini.linear_rank_coefficient_sharp
