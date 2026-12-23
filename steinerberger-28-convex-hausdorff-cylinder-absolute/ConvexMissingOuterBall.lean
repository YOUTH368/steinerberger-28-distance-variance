/- SPDX-License-Identifier: MIT -/
import ConvexMissingInnerBall
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex body containing a half-radius ball and a point protruding
by h (at most 1) contains a ball of radius h/10 outside the unit ball. -/
theorem convex_protruding_outer_ball (K : Set E) (hcv : Convex ℝ K)
    (hInner : closedBall (0:E) (1/2) ⊆ K)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1)
    (x : E) (hx : x∈K) (hxN : 1+h < ‖x‖) :
    ∃ c : E, closedBall c (h/10) ⊆ K \ closedBall (0:E) 1 := by
  let t := h/5
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  let c := (1-t) • x
  have hcN : ‖c‖=(1-t)*‖x‖ := by
    unfold c
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht1)]
  refine ⟨c,?_⟩
  intro z hz
  have hzdist : ‖z-c‖≤h/10 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  let y := t⁻¹ • (z-c)
  have hyN : ‖y‖≤1/2 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
    apply (mul_le_mul_iff_left₀ ht).mp
    rw [mul_right_comm t⁻¹ ‖z-c‖ t,inv_mul_cancel₀ ht.ne',one_mul]
    dsimp [t]
    linarith only [hzdist]
  have hyK : y∈K := hInner (by simpa only [Metric.mem_closedBall,dist_zero_right] using hyN)
  have hzcombo : (1-t) • x + t • y = z := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    change c + (z-c) = z
    rw [add_comm, sub_add_cancel]
  have hzK : z∈K := by
    rw [← hzcombo]
    exact hcv hx hyK (sub_nonneg.mpr ht1.le) ht.le (by ring)
  have hcz : ‖c‖≤‖z‖+‖z-c‖ := by
    calc
      ‖c‖=‖z-(z-c)‖ := by rw [sub_sub_cancel]
      _≤_ := norm_sub_le _ _
  have hmin : 1 < (1-t)*‖x‖-h/10 := by
    have hmul := mul_lt_mul_of_pos_left hxN (sub_pos.mpr ht1)
    have hpoly : 0 ≤ h*(1-h) := mul_nonneg hh.le (sub_nonneg.mpr hh1)
    dsimp [t] at hmul ⊢
    nlinarith only [hmul,hpoly,hh]
  have hzN : 1<‖z‖ := by rw [hcN] at hcz; linarith only [hcz,hzdist,hmin]
  exact ⟨hzK,by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hzN⟩

/-- For equal-volume convex bodies, small missing-volume fraction limits
every outer protrusion. -/
theorem convex_outer_ball_of_small_deficit (K : Set E) (hK : MeasurableSet K)
    (hcv : Convex ℝ K) (hInner : closedBall (0:E) (1/2) ⊆ K)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1)
    (hδ : (volume : Measure E).real (closedBall (0:E) 1 \ K) /
        (volume : Measure E).real (closedBall (0:E) 1) < (h/10)^Module.finrank ℝ E) :
    K ⊆ closedBall (0:E) (1+h) := by
  intro x hx
  by_contra! hxn
  have hxN : 1+h<‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hxn
  obtain ⟨c,hsub⟩ := convex_protruding_outer_ball K hcv hInner h hh hh1 x hx hxN
  let B := closedBall (0:E) 1
  have hBfin : (volume : Measure E) B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : (volume : Measure E) K ≠ ∞ := hV.symm.trans_ne hBfin
  have hfin : (volume : Measure E) (K\B) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset hKfin
  have hb := relative_missing_mass_of_ball (K\B) hfin c (h/10) (by positivity) hsub
  have hSwap : (volume : Measure E) (B\K) = (volume : Measure E) (K\B) :=
    measure_sdiff_symm isClosed_closedBall.measurableSet.nullMeasurableSet hK.nullMeasurableSet hV
      (measure_ne_top_of_subset inter_subset_left hBfin)
  have hSwapReal : (volume : Measure E).real (B\K) = (volume : Measure E).real (K\B) :=
    congrArg ENNReal.toReal hSwap
  change (volume : Measure E).real (B\K) / (volume : Measure E).real B < (h/10)^Module.finrank ℝ E at hδ
  rw [hSwapReal] at hδ
  exact (not_le_of_gt hδ) hb

#print axioms convex_protruding_outer_ball
#print axioms convex_outer_ball_of_small_deficit
end ConvexDistancePolar
