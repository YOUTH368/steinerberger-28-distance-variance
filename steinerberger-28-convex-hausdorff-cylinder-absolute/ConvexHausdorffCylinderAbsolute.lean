/- SPDX-License-Identifier: MIT -/
import ConvexHausdorffCylinderPower
import ConvexHausdorffAbsolute
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An equal-volume ball in arbitrary center and scale. If the squared relative
deficit is below the h/(32r) power, the original Hausdorff distance is
at most h. -/
theorem convex_hausdorff_cylinder_ball_parameter (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0<Module.finrank ℝ E)
    (a : E) (r h : ℝ) (hr : 0<r) (hh : 0<h) (hhr : h≤r/2)
    (hV : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hδ : ((volume : Measure E).real (closedBall a r \ K) /
      (volume : Measure E).real (closedBall a r))^2 < (h/(32*r))^(Module.finrank ℝ E+1)) :
    Metric.hausdorffDist K (closedBall a r) ≤ h := by
  let B := closedBall a r
  let f : E → E := fun x => a+r • x
  let L := f ⁻¹' K
  let U := closedBall (0:E) 1
  let w := ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹)
  have hfSurj : Function.Surjective f := by
    intro y
    refine ⟨r⁻¹ • (y-a),?_⟩
    dsimp [f]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rw [add_comm,sub_add_cancel]
  have hfC : Continuous f := continuous_const.add (continuous_const.smul continuous_id)
  have hLC : IsClosed L := hK.preimage hfC
  have hLcv : Convex ℝ L := (hcv.translate_preimage_right a).smul_preimage r
  have hLne : L.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨z,rfl⟩ := hfSurj x
    exact ⟨z,hx⟩
  have hpre : f ⁻¹' B = U := by
    simpa only [mul_one] using affinity_preimage_closedBall a r 1 hr
  have hBU : (volume : Measure E) U = w*(volume : Measure E) B := by
    rw [← hpre]
    exact volume_affinity_preimage B isClosed_closedBall.measurableSet a r hr
  have hKL : (volume : Measure E) L = w*(volume : Measure E) K :=
    volume_affinity_preimage K hK.measurableSet a r hr
  have hVL : (volume : Measure E) U = (volume : Measure E) L := by rw [hBU,hKL,hV]
  have hpreDiff : f ⁻¹' (B\K)=U\L := by rw [preimage_sdiff,hpre]
  have hDiff : (volume : Measure E) (U\L)=w*(volume : Measure E) (B\K) := by
    rw [← hpreDiff]
    exact volume_affinity_preimage (B\K)
      (isClosed_closedBall.measurableSet.diff hK.measurableSet) a r hr
  have hw0 : w≠0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr _))).ne'
  have hwt : w≠∞ := ENNReal.ofReal_ne_top
  have hwR : 0 < w.toReal := ENNReal.toReal_pos hw0 hwt
  have hδeq : (volume : Measure E).real (U\L)/(volume : Measure E).real U =
      (volume : Measure E).real (B\K)/(volume : Measure E).real B := by
    change ((volume : Measure E) (U\L)).toReal/((volume : Measure E) U).toReal = _
    rw [hDiff,hBU,ENNReal.toReal_mul,ENNReal.toReal_mul]
    exact mul_div_mul_left _ _ hwR.ne'
  have hθ : ((volume : Measure E).real (U\L)/(volume : Measure E).real U)^2 <
      ((h/r)/32)^(Module.finrank ℝ E+1) := by
    rw [hδeq,div_div,mul_comm r 32]
    exact hδ
  obtain ⟨hIn,hOut,_⟩ := convex_hausdorff_cylinder_parameter L hLC hLcv hLne hd hVL
    (h/r) (div_pos hh hr) ((div_le_iff₀ hr).mpr (by linarith)) hθ
  have hpIn : f ⁻¹' closedBall a (r-h) = closedBall (0:E) (1-h/r) := by
    have he : r*(1-h/r)=r-h := by
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hr.ne']
    rw [← he]
    exact affinity_preimage_closedBall a r _ hr
  have hpOut : f ⁻¹' closedBall a (r+h) = closedBall (0:E) (1+h/r) := by
    have he : r*(1+h/r)=r+h := by
      rw [mul_add,mul_one,mul_div_cancel₀ _ hr.ne']
    rw [← he]
    exact affinity_preimage_closedBall a r _ hr
  have hInner : closedBall a (r-h) ⊆ K := by
    intro x hx
    obtain ⟨z,rfl⟩ := hfSurj x
    apply hIn
    rw [← hpIn]
    exact hx
  have hOuter : K ⊆ closedBall a (r+h) := by
    intro x hx
    obtain ⟨z,rfl⟩ := hfSurj x
    change z∈f ⁻¹' closedBall a (r+h)
    rw [hpOut]
    exact hOut hx
  exact hausdorff_le_of_ball_sandwich K a r h hr hh.le (by linarith) hInner hOuter

/-- Actual arbitrary centered equal-volume ball with radius r>0:
small squared missing fraction controls the scale-free Hausdorff distance with exponent d+1. -/
theorem convex_hausdorff_cylinder_ball_power_le_deficit (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0 < Module.finrank ℝ E)
    (a : E) (r : ℝ) (hr : 0<r)
    (hV : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hδ : ((volume : Measure E).real (closedBall a r \ K) /
      (volume : Measure E).real (closedBall a r))^2 < ((1:ℝ)/64)^(Module.finrank ℝ E+1)) :
    (Metric.hausdorffDist K (closedBall a r)/(32*r))^(Module.finrank ℝ E+1) ≤
      ((volume : Measure E).real (closedBall a r \ K) /
        (volume : Measure E).real (closedBall a r))^2 := by
  let B := closedBall a r
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let H := Metric.hausdorffDist K B
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  change (H/(32*r))^(Module.finrank ℝ E+1)≤δ^2
  rcases eq_or_lt_of_le hH0 with hH|hH
  · rw [← hH,zero_div,zero_pow (by omega : Module.finrank ℝ E+1≠0)]
    exact sq_nonneg _
  · have hθ : δ^2<((r/2)/(32*r))^(Module.finrank ℝ E+1) := by
      rw [show (r/2)/(32*r) = 1/64 by field_simp [hr.ne']; norm_num]
      exact hδ
    have hHr : H≤r/2 := convex_hausdorff_cylinder_ball_parameter K hK hcv hne hd a r (r/2) hr (by linarith) le_rfl hV hθ
    have hcont : Continuous (fun y : ℝ => (y/(32*r))^(Module.finrank ℝ E+1)) := by fun_prop
    have he : ∀ᶠ h : ℝ in 𝓝[<] H, (h/(32*r))^(Module.finrank ℝ E+1)≤δ^2 := by
      filter_upwards [self_mem_nhdsWithin (s:=Iio H),
        (eventually_gt_nhds hH).filter_mono nhdsWithin_le_nhds] with h hh hp
      by_contra! hn
      have h' := convex_hausdorff_cylinder_ball_parameter K hK hcv hne hd a r h hr hp (hh.le.trans hHr) hV hn
      change H≤h at h'
      exact (not_le_of_gt hh) h'
    exact le_of_tendsto_of_tendsto hcont.continuousAt.continuousWithinAt tendsto_const_nhds he

#print axioms convex_hausdorff_cylinder_ball_parameter
#print axioms convex_hausdorff_cylinder_ball_power_le_deficit
end ConvexDistancePolar
