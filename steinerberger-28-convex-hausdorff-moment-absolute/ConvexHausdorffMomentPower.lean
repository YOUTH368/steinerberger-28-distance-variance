/- SPDX-License-Identifier: MIT -/
import ConvexWeightedCylinderMass
import ConvexWeightedMomentDefect
import ConvexHausdorffAbsolute
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual radial moment deficit controls a sharper local Hausdorff
power than its unweighted volume deficit does. -/
theorem convex_hausdorff_moment_parameter (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0<Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1)=(volume : Measure E) K)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hG : ((∫ z : E, ‖z‖^2 ∂normalizedVolume K)-
      (∫ z : E, ‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)))^2 <
      (h/32)^(Module.finrank ℝ E+3)) :
    closedBall (0:E) (1-h/2) ⊆ K ∧ K ⊆ closedBall (0:E) (1+h) ∧
      Metric.hausdorffDist K (closedBall (0:E) 1) ≤ h := by
  let B := closedBall (0:E) 1
  let G := (∫ z : E, ‖z‖^2 ∂normalizedVolume K)-
    (∫ z : E, ‖z‖^2 ∂normalizedVolume B)
  have hBfin : (volume : Measure E) B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : (volume : Measure E) K≠∞ := hV.symm.trans_ne hBfin
  have hBpos : (volume : Measure E) B≠0 := (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hb := convex_isBounded_of_positive_finite_volume K hK.measurableSet hcv (hV.symm.trans_ne hBpos) hKfin
  have hPower (T : Set E) (hT : MeasurableSet T)
      (hw : (T⊆B\K ∧ ∀ z∈T,h/8≤1-‖z‖^2) ∨
        (T⊆K\B ∧ ∀ z∈T,h/8≤‖z‖^2-1))
      (hmass : (h/32)^(Module.finrank ℝ E+1)≤
        ((volume : Measure E).real T/(volume : Measure E).real B)^2) : False := by
    have hm := normalized_moment_defect_ge_weighted_region K hK.measurableSet hb hV T hT (h/8) hw
    let m := (volume : Measure E).real T/(volume : Measure E).real B
    have hm0 : 0≤m := div_nonneg measureReal_nonneg measureReal_nonneg
    change (h/32)^(Module.finrank ℝ E+1)≤m^2 at hmass
    have hm' : (h/8)*m≤G := by
      change (h/8)*(volume : Measure E).real T/(volume : Measure E).real B ≤ G at hm
      rw [mul_div_assoc] at hm; exact hm
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤h/8) hm0) hm' 2
    rw [mul_pow] at hsq
    have hh32 : 0≤h/32 := by positivity
    have hq : (h/32)^2≤(h/8)^2 := pow_le_pow_left₀ hh32 (by linarith) 2
    have hmul := mul_le_mul hq hmass (pow_nonneg hh32 _) (sq_nonneg _)
    have hfin : (h/32)^(Module.finrank ℝ E+3)≤G^2 := by
      calc
        _ = (h/32)^2*(h/32)^(Module.finrank ℝ E+1) := by
          rw [show Module.finrank ℝ E+3=2+(Module.finrank ℝ E+1) by omega,pow_add]
        _ ≤ _ := hmul
        _ ≤ _ := hsq
    exact (not_le_of_gt hG) hfin
  have hInner : closedBall (0:E) (1-h/2) ⊆ K := by
    intro y hy
    by_contra! hn
    have hyN : ‖y‖≤1-h/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
    let T := (B\K) ∩ {z : E| ‖z‖^2≤1-h/8}
    have hT : MeasurableSet T := (isClosed_closedBall.measurableSet.diff hK.measurableSet).inter (by
      apply IsClosed.measurableSet; exact isClosed_le (by fun_prop) continuous_const)
    have hm := convex_missing_inner_weighted_cylinder_mass K hK hcv hne hd h hh hh1 y hyN hn
    exact hPower T hT (Or.inl ⟨inter_subset_left,fun z hz => by
      have hweight : ‖z‖^2≤1-h/8 := hz.2
      linarith⟩) hm
  have hOuter : K ⊆ closedBall (0:E) (1+h) := by
    intro x hx
    by_contra! hn
    have hxN : 1+h<‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hn
    let T := (K\B) ∩ {z : E| 1+h/2≤‖z‖^2}
    have hT : MeasurableSet T := (hK.measurableSet.diff isClosed_closedBall.measurableSet).inter (by
      apply IsClosed.measurableSet; exact isClosed_le continuous_const (by fun_prop))
    have hm := convex_outer_weighted_cylinder_mass K hcv hd h hh hh1 hInner hV x hx hxN
    exact hPower T hT (Or.inr ⟨inter_subset_left,fun z hz => by
      have hweight : 1+h/2≤‖z‖^2 := hz.2
      linarith⟩) hm
  refine ⟨hInner,hOuter,?_⟩
  exact hausdorff_le_of_ball_sandwich K (0:E) 1 h zero_lt_one hh.le (by linarith)
    ((closedBall_subset_closedBall (by linarith : 1-h≤1-h/2)).trans hInner) hOuter


/-- Squared moment deficit controls H^(d+3) at small deficit. -/
theorem convex_hausdorff_moment_power_le_defect (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0<Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1)=(volume : Measure E) K)
    (hG : ((∫ z : E, ‖z‖^2 ∂normalizedVolume K)-
      (∫ z : E, ‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)))^2 <
      ((1:ℝ)/64)^(Module.finrank ℝ E+3)) :
    (Metric.hausdorffDist K (closedBall (0:E) 1)/32)^(Module.finrank ℝ E+3)≤
      ((∫ z : E, ‖z‖^2 ∂normalizedVolume K)-
      (∫ z : E, ‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)))^2 := by
  let H := Metric.hausdorffDist K (closedBall (0:E) 1)
  let G := (∫ z : E, ‖z‖^2 ∂normalizedVolume K)-
      (∫ z : E, ‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1))
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  change (H/32)^(Module.finrank ℝ E+3)≤G^2
  rcases eq_or_lt_of_le hH0 with h0|hpp
  · rw [←h0,zero_div,zero_pow (by omega : Module.finrank ℝ E+3≠0)]
    exact sq_nonneg _
  · have hg : G^2<((1/2:ℝ)/32)^(Module.finrank ℝ E+3) := by
      norm_num only [show ((1/2:ℝ)/32)=1/64 by norm_num]; exact hG
    have hHalf : H≤1/2 := (convex_hausdorff_moment_parameter K hK hcv hne hd hV (1/2)
      (by norm_num) le_rfl hg).2.2
    have hcont : Continuous (fun h : ℝ => (h/32)^(Module.finrank ℝ E+3)) := by fun_prop
    have he : ∀ᶠ h : ℝ in 𝓝[<] H, (h/32)^(Module.finrank ℝ E+3)≤G^2 := by
      filter_upwards [self_mem_nhdsWithin (s:=Iio H),
        (eventually_gt_nhds hpp).filter_mono nhdsWithin_le_nhds] with h hh hp
      by_contra! hn
      have h' := (convex_hausdorff_moment_parameter K hK hcv hne hd hV h hp (hh.le.trans hHalf) hn).2.2
      change H≤h at h'
      exact (not_le_of_gt hh) h'
    exact le_of_tendsto_of_tendsto hcont.continuousAt.continuousWithinAt tendsto_const_nhds he
#print axioms convex_hausdorff_moment_parameter
#print axioms convex_hausdorff_moment_power_le_defect
end ConvexDistancePolar
