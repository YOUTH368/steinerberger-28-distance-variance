/- SPDX-License-Identifier: MIT -/
import ConvexMissingOuterBall
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A two-sided concentric-ball sandwich implies a Hausdorff bound. -/
theorem hausdorff_le_of_concentric_ball_sandwich
    (K : Set E) (h : ℝ) (hh : 0≤h) (hh1 : h≤1)
    (hInner : closedBall (0:E) (1-h) ⊆ K)
    (hOuter : K ⊆ closedBall (0:E) (1+h)) :
    Metric.hausdorffDist K (closedBall (0:E) 1) ≤ h := by
  apply Metric.hausdorffDist_le_of_mem_dist hh
  · intro x hx
    have hxN : ‖x‖≤1+h := by simpa only [Metric.mem_closedBall,dist_zero_right] using hOuter hx
    have hden : 0<1+h := by linarith
    let z := (1+h)⁻¹ • x
    have hzN : ‖z‖≤1 := by
      unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hden.le)]
      apply (mul_le_mul_iff_left₀ hden).mp
      rw [mul_right_comm (1+h)⁻¹ ‖x‖ (1+h),inv_mul_cancel₀ hden.ne',one_mul,one_mul]
      exact hxN
    refine ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using hzN,?_⟩
    have he : x-z=(h/(1+h)) • x := by
      unfold z
      have hcoef : 1-(1+h)⁻¹ = h/(1+h) := by field_simp [hden.ne']; ring
      rw [← hcoef,sub_smul,one_smul]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh hden.le)]
    calc
      _≤ (h/(1+h))*(1+h) := mul_le_mul_of_nonneg_left hxN (div_nonneg hh hden.le)
      _=h := div_mul_cancel₀ _ hden.ne'
  · intro x hx
    have hxN : ‖x‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    let z := (1-h) • x
    have hzN : ‖z‖≤1-h := by
      unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh1)]
      nlinarith only [mul_le_mul_of_nonneg_left hxN (sub_nonneg.mpr hh1)]
    refine ⟨z,hInner (by simpa only [Metric.mem_closedBall,dist_zero_right] using hzN),?_⟩
    have he : x-z=h • x := by
      calc
        x-z = (1:ℝ) • x - (1-h) • x := by dsimp [z]; rw [one_smul]
        _ = (1-(1-h)) • x := (sub_smul (1:ℝ) (1-h) x).symm
        _ = h • x := by rw [show 1-(1-h)=h by ring]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hh]
    nlinarith only [mul_le_mul_of_nonneg_left hxN hh]

/-- Small missing volume fraction gives a concentric sandwich and
Hausdorff bound. The scale is the unit ball, and h may be any positive
test radius up to one satisfying the strict volume threshold. -/
theorem convex_hausdorff_of_small_deficit_parameter
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1)
    (hδ : (volume : Measure E).real (closedBall (0:E) 1 \ K) /
      (volume : Measure E).real (closedBall (0:E) 1) < (h/10)^Module.finrank ℝ E) :
    closedBall (0:E) (1-h) ⊆ K ∧ K ⊆ closedBall (0:E) (1+h) ∧
      Metric.hausdorffDist K (closedBall (0:E) 1) ≤ h := by
  let d := Module.finrank ℝ E
  have h1 : (h/10)^d ≤ (h/2)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (h/10)^d ≤ ((1/2:ℝ)/2)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hI := convex_inner_ball_of_small_deficit K hK hcv hne h hh hh1 (hδ.trans_le h1)
  have hIhalf := convex_inner_ball_of_small_deficit K hK hcv hne (1/2) (by norm_num)
    (by norm_num) (hδ.trans_le h2)
  have hIhalf' : closedBall (0:E) (1/2) ⊆ K := by simpa only [show 1-(1/2:ℝ) = 1/2 by norm_num] using hIhalf
  have hO := convex_outer_ball_of_small_deficit K hK.measurableSet hcv hIhalf' hV h hh hh1 hδ
  exact ⟨hI,hO,hausdorff_le_of_concentric_ball_sandwich K h hh.le hh1 hI hO⟩

/-- A normalized quantitative Hausdorff-power bound, taking the left
limit of the strict test-radius sandwich. -/
theorem convex_hausdorff_power_le_deficit (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0 < Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (hδ : (volume : Measure E).real (closedBall (0:E) 1 \ K) /
      (volume : Measure E).real (closedBall (0:E) 1) < ((1:ℝ)/10)^Module.finrank ℝ E) :
    (Metric.hausdorffDist K (closedBall (0:E) 1)/10)^Module.finrank ℝ E ≤
      (volume : Measure E).real (closedBall (0:E) 1 \ K) /
      (volume : Measure E).real (closedBall (0:E) 1) := by
  let B := closedBall (0:E) 1
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let H := Metric.hausdorffDist K B
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  change (H/10)^Module.finrank ℝ E≤δ
  rcases eq_or_lt_of_le hH0 with hH|hH
  · rw [← hH,zero_div,zero_pow hd.ne']
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  · have hH1 : H≤1 :=
      (convex_hausdorff_of_small_deficit_parameter K hK hcv hne hV 1 zero_lt_one le_rfl hδ).2.2
    have hcont : Continuous (fun y : ℝ => (y/10)^Module.finrank ℝ E) := by fun_prop
    have he : ∀ᶠ h : ℝ in 𝓝[<] H, (h/10)^Module.finrank ℝ E ≤ δ := by
      filter_upwards [self_mem_nhdsWithin (s:=Iio H),
        (eventually_gt_nhds hH).filter_mono nhdsWithin_le_nhds] with h hh hp
      by_contra! hn
      have h' := (convex_hausdorff_of_small_deficit_parameter K hK hcv hne hV
        h hp (hh.le.trans hH1) hn).2.2
      change H≤h at h'
      exact (not_le_of_gt hh) h'
    exact le_of_tendsto_of_tendsto hcont.continuousAt.continuousWithinAt tendsto_const_nhds he

#print axioms hausdorff_le_of_concentric_ball_sandwich
#print axioms convex_hausdorff_of_small_deficit_parameter
#print axioms convex_hausdorff_power_le_deficit
end ConvexDistancePolar
