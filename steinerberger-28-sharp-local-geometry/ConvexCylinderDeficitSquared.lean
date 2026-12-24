/- SPDX-License-Identifier: MIT -/
import AxialCylinderHaarMass
import ConvexAxialCylinderCaps
import ConvexHausdorffDeficit
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar

/-- A squared cylinder lower bound with a common threshold base. The
integer power form avoids singular square roots in the final estimate. -/
theorem cylinder_square_power_lower {d : ℕ} (hd : 0<d)
    {h a r δ : ℝ} (hh : 0≤h) (hr : 0≤r)
    (ha : h/32≤a) (hR : h/32≤r^2)
    (hδ : a*r^(d-1)≤δ) :
    (h/32)^(d+1) ≤ δ^2 := by
  have hb : 0≤h/32 := by positivity
  have ha0 : 0≤a := hb.trans ha
  have hA2 := pow_le_pow_left₀ hb ha 2
  have hRpow := pow_le_pow_left₀ hb hR (d-1)
  have hprod := mul_le_mul hA2 hRpow (pow_nonneg hb _) (sq_nonneg a)
  calc
    _ = (h/32)^2*(h/32)^(d-1) := by rw [show d+1=2+(d-1) by omega,pow_add]
    _ ≤ a^2*(r^2)^(d-1) := hprod
    _ = (a*r^(d-1))^2 := by
      rw [mul_pow,show (r^2)^(d-1)=(r^(d-1))^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm 2]]
    _ ≤ δ^2 := pow_le_pow_left₀ (mul_nonneg ha0 (pow_nonneg hr _)) hδ 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- With a positive test radius h≤1/2, the missing volume squared
threshold ensures an inner radius at least 1−h/2. The sharper exponent
comes from the exact axial cylinder product measure. -/
theorem convex_inner_ball_of_cylinder_deficit
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hδ : ((volume : Measure E).real (closedBall (0:E) 1\K)/
      (volume : Measure E).real (closedBall (0:E) 1))^2 <
        (h/32)^(Module.finrank ℝ E+1)) :
    closedBall (0:E) (1-h/2) ⊆ K := by
  intro y hy
  by_contra! hyn
  have hyN : ‖y‖≤1-h/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  obtain ⟨e,he,hsup⟩ := convex_missing_support_direction K hK hcv hne (h/2) y hyN hyn
  let r := Real.sqrt (h/4)
  let T := closedBall (0:E) 1\K
  have hTfin : (volume : Measure E) T ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=h/4 := Real.sq_sqrt (by positivity)
  have hsub : ∀ s∈Icc (1-h/2) (1-(h/2)/2), ∀ w:E,
      ⟪e,w⟫_ℝ=0 → ‖w‖≤r → s • e+w∈T := by
    intro s hs w hw hwN
    have hw2 := pow_le_pow_left₀ (norm_nonneg _) hwN 2
    rw [hr2] at hw2
    exact convex_inner_axial_cylinder K e he (h/2) (by linarith) (by linarith)
      hsup s hs w hw (by linarith only [hw2])
  have hM := axial_cylinder_relative_mass_le T hTfin e he (1-h/2) (1-(h/2)/2)
    r (by linarith) hr hsub
  rw [show (1-(h/2)/2)-(1-h/2)=h/4 by ring] at hM
  have hM' : (h/8)*r^(Module.finrank ℝ E-1) ≤
      (volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1) := by
    nlinarith only [hM]
  have hs := cylinder_square_power_lower hd hh.le hr
    (show h/32≤h/8 by linarith) (show h/32≤r^2 by rw [hr2]; linarith) hM'
  exact (not_le_of_gt hδ) hs

/-- Equal-volume convex bodies cannot have an outer protrusion h when
the squared relative missing volume is below the common cylinder
power threshold and the inner radius is at least 1−h/2. -/
theorem convex_outer_ball_of_cylinder_deficit
    (K : Set E) (hK : MeasurableSet K) (hcv : Convex ℝ K)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hInner : closedBall (0:E) (1-h/2) ⊆ K)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (hδ : ((volume : Measure E).real (closedBall (0:E) 1\K)/
      (volume : Measure E).real (closedBall (0:E) 1))^2 <
        (h/32)^(Module.finrank ℝ E+1)) :
    K ⊆ closedBall (0:E) (1+h) := by
  intro x hx
  by_contra! hxn
  have hxN : 1+h<‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hxn
  let R := ‖x‖
  have hR0 : 0<R := by change 0<‖x‖; linarith
  let e : E := R⁻¹ • x
  have he : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR0.le)]
    change R⁻¹*R=1
    exact inv_mul_cancel₀ hR0.ne'
  have hxe : R • e=x := by unfold e; rw [smul_smul,mul_inv_cancel₀ hR0.ne',one_smul]
  have hx' : R • e∈K := by rw [hxe]; exact hx
  let r := Real.sqrt (h/32)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=h/32 := Real.sq_sqrt (by positivity)
  let B := closedBall (0:E) 1
  let T := K\B
  have hBfin : (volume : Measure E) B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : (volume : Measure E) K ≠ ∞ := hV.symm.trans_ne hBfin
  have hTfin : (volume : Measure E) T ≠ ∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hsub : ∀ s∈Icc (1+h/4) (1+h/2), ∀ w:E, ⟪e,w⟫_ℝ=0 → ‖w‖≤r →
    s • e+w∈T := by
    intro s hs w hw hwN
    have hw2 := pow_le_pow_left₀ (norm_nonneg _) hwN 2
    rw [hr2] at hw2
    exact convex_outer_axial_cylinder K hcv e he h (h/2) R hh hh1 (by positivity) le_rfl
      hInner hxN.le hx' s hs w hw hw2
  have hM := axial_cylinder_relative_mass_le T hTfin e he (1+h/4) (1+h/2) r (by linarith) hr hsub
  rw [show (1+h/2)-(1+h/4)=h/4 by ring] at hM
  have hM' : (h/8)*r^(Module.finrank ℝ E-1) ≤
      (volume : Measure E).real T/(volume : Measure E).real B := by nlinarith only [hM]
  have hs := cylinder_square_power_lower hd hh.le hr
    (show h/32≤h/8 by linarith) (show h/32≤r^2 by rw [hr2]) hM'
  have hSwap : (volume : Measure E) (B\K) = (volume : Measure E) (K\B) :=
    measure_sdiff_symm isClosed_closedBall.measurableSet.nullMeasurableSet hK.nullMeasurableSet hV
      (measure_ne_top_of_subset inter_subset_left hBfin)
  have hSwapReal : (volume : Measure E).real (B\K) = (volume : Measure E).real T :=
    congrArg ENNReal.toReal hSwap
  change ((volume : Measure E).real (B\K)/(volume : Measure E).real B)^2 <
    (h/32)^(Module.finrank ℝ E+1) at hδ
  rw [hSwapReal] at hδ
  exact (not_le_of_gt hδ) hs

#print axioms cylinder_square_power_lower
#print axioms convex_inner_ball_of_cylinder_deficit
#print axioms convex_outer_ball_of_cylinder_deficit
end ConvexDistancePolar
