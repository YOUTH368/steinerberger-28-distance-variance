/- SPDX-License-Identifier: MIT -/
import ConvexWeightedMomentDefect
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact signed shifted radial moment difference equals its weighted
symmetric-difference integral, without any equal-volume assumption. -/
theorem raw_signed_radial_moment_eq_symmdiff (K:Set E) (hK:MeasurableSet K)
    (hb:Bornology.IsBounded K) :
    let B := closedBall (0:E) 1
    (∫ x:E in K, ‖x‖^2-1)-(∫ x:E in B, ‖x‖^2-1) =
      ∫ x:E in (K\B)∪(B\K), |‖x‖^2-1| := by
  dsimp only
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let f : E→ℝ := fun x=>‖x‖^2-1
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hKfin : μ K≠∞ := measure_ne_top_of_subset hR measure_closedBall_lt_top.ne
  have hiK : IntegrableOn (fun x:E => ‖x‖^2) K μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK 0 R hR hKfin
  have hiB : IntegrableOn (fun x:E => ‖x‖^2) B μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB 0 1 Subset.rfl hBfin
  have hFK : IntegrableOn f K μ := hiK.sub (integrableOn_const hKfin)
  have hFB : IntegrableOn f B μ := hiB.sub (integrableOn_const hBfin)
  have hO : IntegrableOn f (K\B) μ := hFK.mono_set sdiff_subset
  have hI : IntegrableOn f (B\K) μ := hFB.mono_set sdiff_subset
  have hEqO : (∫ x:E in K\B, |f x|) = ∫ x:E in K\B, f x := by
    apply setIntegral_congr_fun (hK.diff hB)
    intro x hx
    have hn : 1<‖x‖ := by simpa only [B,mem_closedBall,dist_zero_right,not_le] using hx.2
    have hh := pow_le_pow_left₀ zero_le_one hn.le 2
    change |‖x‖^2-1|=‖x‖^2-1
    rw [abs_of_nonneg (by linarith : 0≤‖x‖^2-1)]
  have hEqI : (∫ x:E in B\K, |f x|) = -(∫ x:E in B\K, f x) := by
    rw [←integral_neg]
    apply setIntegral_congr_fun (hB.diff hK)
    intro x hx
    have hn : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx.1
    have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
    change |‖x‖^2-1|= -(‖x‖^2-1)
    rw [abs_of_nonpos (by linarith : ‖x‖^2-1≤0)]
  have hdis : Disjoint (K\B) (B\K) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact hx.2 hy.1
  have hKO : K\(K∩B)=K\B := by ext x; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  have hBO : B\(K∩B)=B\K := by ext x; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  have hIK := setIntegral_sdiff (hK.inter hB) hFK (inter_subset_left : K∩B⊆K)
  have hIB := setIntegral_sdiff (hK.inter hB) hFB (inter_subset_right : K∩B⊆B)
  rw [hKO] at hIK
  rw [hBO] at hIB
  change (∫ x:E in K,f x)-(∫ x:E in B,f x)=∫ x:E in (K\B)∪(B\K),|f x|
  rw [setIntegral_union hdis (hB.diff hK) hO.abs hI.abs,hEqO,hEqI,hIK,hIB]
  ring

end OutwardTopGraph
#print axioms OutwardTopGraph.raw_signed_radial_moment_eq_symmdiff
