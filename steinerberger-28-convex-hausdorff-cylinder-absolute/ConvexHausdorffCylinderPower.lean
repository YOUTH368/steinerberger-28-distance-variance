/- SPDX-License-Identifier: MIT -/
import ConvexCylinderDeficitSquared
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Two-sided concentric sandwich from the sharper cylinder threshold. -/
theorem convex_hausdorff_cylinder_parameter
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hd : 0<Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hδ : ((volume : Measure E).real (closedBall (0:E) 1\K)/
      (volume : Measure E).real (closedBall (0:E) 1))^2 <
        (h/32)^(Module.finrank ℝ E+1)) :
    closedBall (0:E) (1-h) ⊆ K ∧ K ⊆ closedBall (0:E) (1+h) ∧
      Metric.hausdorffDist K (closedBall (0:E) 1) ≤ h := by
  have hIhalf := convex_inner_ball_of_cylinder_deficit K hK hcv hne hd h hh hh1 hδ
  have hO := convex_outer_ball_of_cylinder_deficit K hK.measurableSet hcv hd h hh hh1 hIhalf hV hδ
  have hI : closedBall (0:E) (1-h) ⊆ K :=
    (closedBall_subset_closedBall (by linarith)).trans hIhalf
  exact ⟨hI,hO,hausdorff_le_of_concentric_ball_sandwich K h hh.le (by linarith) hI hO⟩

/-- Improved order for a normalized equal-volume convex body. The
condition is a strict squared-volume threshold and the conclusion
has the integer power d+1, avoiding real-power conventions. -/
theorem convex_hausdorff_cylinder_power_le_deficit
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hd : 0<Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (hδ : ((volume : Measure E).real (closedBall (0:E) 1\K)/
      (volume : Measure E).real (closedBall (0:E) 1))^2 <
      ((1:ℝ)/64)^(Module.finrank ℝ E+1)) :
    (Metric.hausdorffDist K (closedBall (0:E) 1)/32)^(Module.finrank ℝ E+1) ≤
      ((volume : Measure E).real (closedBall (0:E) 1\K)/
        (volume : Measure E).real (closedBall (0:E) 1))^2 := by
  let B := closedBall (0:E) 1
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let H := Metric.hausdorffDist K B
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  change (H/32)^(Module.finrank ℝ E+1)≤δ^2
  rcases eq_or_lt_of_le hH0 with hH|hH
  · rw [← hH,zero_div,zero_pow (by omega : Module.finrank ℝ E+1≠0)]
    exact sq_nonneg _
  · have hθ : δ^2<((1/2:ℝ)/32)^(Module.finrank ℝ E+1) := by
      rw [show (1/2:ℝ)/32=1/64 by norm_num]; exact hδ
    have hH1 : H≤1/2 :=
      (convex_hausdorff_cylinder_parameter K hK hcv hne hd hV
        (1/2) (by norm_num) le_rfl hθ).2.2
    have hcont : Continuous (fun y : ℝ => (y/32)^(Module.finrank ℝ E+1)) := by fun_prop
    have he : ∀ᶠ h : ℝ in 𝓝[<] H, (h/32)^(Module.finrank ℝ E+1)≤δ^2 := by
      filter_upwards [self_mem_nhdsWithin (s:=Iio H),
        (eventually_gt_nhds hH).filter_mono nhdsWithin_le_nhds] with h hh hp
      by_contra! hn
      have h' := (convex_hausdorff_cylinder_parameter K hK hcv hne hd hV
        h hp (hh.le.trans hH1) hn).2.2
      change H≤h at h'
      exact (not_le_of_gt hh) h'
    exact le_of_tendsto_of_tendsto hcont.continuousAt.continuousWithinAt tendsto_const_nhds he

#print axioms convex_hausdorff_cylinder_parameter
#print axioms convex_hausdorff_cylinder_power_le_deficit
end ConvexDistancePolar
