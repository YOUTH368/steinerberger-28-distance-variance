/- SPDX-License-Identifier: MIT -/
import ConvexHausdorffDeficit
import ConvexGeometryCore
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- General centered ball sandwich in the original scale. -/
theorem hausdorff_le_of_ball_sandwich (K : Set E) (a : E) (r h : ℝ)
    (hr : 0<r) (hh : 0≤h) (hhr : h≤r)
    (hInner : closedBall a (r-h) ⊆ K)
    (hOuter : K ⊆ closedBall a (r+h)) :
    Metric.hausdorffDist K (closedBall a r) ≤ h := by
  apply Metric.hausdorffDist_le_of_mem_dist hh
  · intro x hx
    have hxN : ‖x-a‖≤r+h := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hOuter hx
    have hden : 0<r+h := by linarith
    let z := a+(r/(r+h)) • (x-a)
    have hzN : ‖z-a‖≤r := by
      unfold z
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr.le hden.le)]
      calc
        _≤ (r/(r+h))*(r+h) := mul_le_mul_of_nonneg_left hxN (div_nonneg hr.le hden.le)
        _=r := div_mul_cancel₀ _ hden.ne'
    refine ⟨z,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hzN,?_⟩
    have he : x-z=(h/(r+h)) • (x-a) := by
      have hcoef : 1-r/(r+h)=h/(r+h) := by
        apply (mul_right_cancel₀ hden.ne')
        rw [sub_mul,one_mul,div_mul_cancel₀ _ hden.ne',div_mul_cancel₀ _ hden.ne']
        ring
      calc
        x-z = (1:ℝ) • (x-a) - (r/(r+h)) • (x-a) := by
          simp [z,sub_add_eq_sub_sub]
        _ = (1-r/(r+h)) • (x-a) := (sub_smul (1:ℝ) (r/(r+h)) (x-a)).symm
        _ = _ := by rw [hcoef]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh hden.le)]
    calc
      _≤ (h/(r+h))*(r+h) := mul_le_mul_of_nonneg_left hxN (div_nonneg hh hden.le)
      _=h := div_mul_cancel₀ _ hden.ne'
  · intro x hx
    have hxN : ‖x-a‖≤r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    let z := a+((r-h)/r) • (x-a)
    have hcoef0 : 0≤(r-h)/r := div_nonneg (sub_nonneg.mpr hhr) hr.le
    have hzN : ‖z-a‖≤r-h := by
      unfold z
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hcoef0]
      calc
        _≤ ((r-h)/r)*r := mul_le_mul_of_nonneg_left hxN hcoef0
        _=r-h := div_mul_cancel₀ _ hr.ne'
    refine ⟨z,hInner (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hzN),?_⟩
    have he : x-z=(h/r) • (x-a) := by
      have hcoef : 1-(r-h)/r=h/r := by
        apply (mul_right_cancel₀ hr.ne')
        rw [sub_mul,one_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hr.ne']
        ring
      calc
        x-z = (1:ℝ) • (x-a) - ((r-h)/r) • (x-a) := by
          simp [z,sub_add_eq_sub_sub]
        _ = (1-(r-h)/r) • (x-a) := (sub_smul (1:ℝ) ((r-h)/r) (x-a)).symm
        _ = _ := by rw [hcoef]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hh hr.le)]
    calc
      _≤ (h/r)*r := mul_le_mul_of_nonneg_left hxN (div_nonneg hh hr.le)
      _=h := div_mul_cancel₀ _ hr.ne'

/-- An equal-volume ball in arbitrary center and scale. If the relative
deficit is below the h/(10r) power, the original Hausdorff distance is
at most h. -/
theorem convex_hausdorff_ball_parameter (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty)
    (a : E) (r h : ℝ) (hr : 0<r) (hh : 0<h) (hhr : h≤r)
    (hV : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hδ : (volume : Measure E).real (closedBall a r \ K) /
      (volume : Measure E).real (closedBall a r) < (h/(10*r))^Module.finrank ℝ E) :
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
  have hθ : (volume : Measure E).real (U\L)/(volume : Measure E).real U <
      ((h/r)/10)^Module.finrank ℝ E := by
    rw [hδeq,div_div,mul_comm r 10]
    exact hδ
  obtain ⟨hIn,hOut,_⟩ := convex_hausdorff_of_small_deficit_parameter L hLC hLcv hLne hVL
    (h/r) (div_pos hh hr) ((div_le_one hr).mpr hhr) hθ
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
  exact hausdorff_le_of_ball_sandwich K a r h hr hh.le hhr hInner hOuter

/-- Actual arbitrary centered equal-volume ball with radius r>0:
small missing fraction controls the scale-free Hausdorff distance. -/
theorem convex_hausdorff_ball_power_le_deficit (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (hd : 0 < Module.finrank ℝ E)
    (a : E) (r : ℝ) (hr : 0<r)
    (hV : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hδ : (volume : Measure E).real (closedBall a r \ K) /
      (volume : Measure E).real (closedBall a r) < ((1:ℝ)/10)^Module.finrank ℝ E) :
    (Metric.hausdorffDist K (closedBall a r)/(10*r))^Module.finrank ℝ E ≤
      (volume : Measure E).real (closedBall a r \ K) /
        (volume : Measure E).real (closedBall a r) := by
  let B := closedBall a r
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let H := Metric.hausdorffDist K B
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  change (H/(10*r))^Module.finrank ℝ E≤δ
  rcases eq_or_lt_of_le hH0 with hH|hH
  · rw [← hH,zero_div,zero_pow hd.ne']
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  · have hθ : δ<(r/(10*r))^Module.finrank ℝ E := by
      rw [show r/(10*r) = 1/10 by field_simp [hr.ne']]
      exact hδ
    have hHr : H≤r := convex_hausdorff_ball_parameter K hK hcv hne a r r hr hr le_rfl hV hθ
    have hcont : Continuous (fun y : ℝ => (y/(10*r))^Module.finrank ℝ E) := by fun_prop
    have he : ∀ᶠ h : ℝ in 𝓝[<] H, (h/(10*r))^Module.finrank ℝ E≤δ := by
      filter_upwards [self_mem_nhdsWithin (s:=Iio H),
        (eventually_gt_nhds hH).filter_mono nhdsWithin_le_nhds] with h hh hp
      by_contra! hn
      have h' := convex_hausdorff_ball_parameter K hK hcv hne a r h hr hp (hh.le.trans hHr) hV hn
      change H≤h at h'
      exact (not_le_of_gt hh) h'
    exact le_of_tendsto_of_tendsto hcont.continuousAt.continuousWithinAt tendsto_const_nhds he

#print axioms hausdorff_le_of_ball_sandwich
#print axioms convex_hausdorff_ball_parameter
#print axioms convex_hausdorff_ball_power_le_deficit
end ConvexDistancePolar
