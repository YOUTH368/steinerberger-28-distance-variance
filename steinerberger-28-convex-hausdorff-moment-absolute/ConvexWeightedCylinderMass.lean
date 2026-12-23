/- SPDX-License-Identifier: MIT -/
import ConvexCylinderDeficitSquared
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convex_missing_inner_weighted_cylinder_mass
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (y : E) (hy : ‖y‖≤1-h/2) (hyn : y∉K) :
    let T := (closedBall (0:E) 1\K) ∩ {z : E | ‖z‖^2≤1-h/8}
    (h/32)^(Module.finrank ℝ E+1) ≤
      ((volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1))^2 := by
  dsimp only
  obtain ⟨e,he,hsup⟩ := convex_missing_support_direction K hK hcv hne (h/2) y hy hyn
  let r := Real.sqrt (h/4)
  let T := (closedBall (0:E) 1\K) ∩ {z : E | ‖z‖^2≤1-h/8}
  have hTfin : (volume : Measure E) T ≠ ∞ :=
    measure_ne_top_of_subset (inter_subset_left.trans sdiff_subset) measure_closedBall_lt_top.ne
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=h/4 := Real.sq_sqrt (by positivity)
  have hsub : ∀ s∈Icc (1-h/2) (1-(h/2)/2), ∀ w:E,
      ⟪e,w⟫_ℝ=0 → ‖w‖≤r → s • e+w∈T := by
    intro s hs w hw hwN
    have hw2 := pow_le_pow_left₀ (norm_nonneg _) hwN 2
    rw [hr2] at hw2
    refine ⟨convex_inner_axial_cylinder K e he (h/2) (by linarith) (by linarith)
      hsup s hs w hw (by linarith only [hw2]),?_⟩
    change ‖s • e+w‖^2≤1-h/8
    have hs0 : 0≤s := by linarith [hs.1]
    have hs2 : s^2≤(1-(h/2)/2)^2 := (sq_le_sq₀ hs0 (by linarith : 0≤1-(h/2)/2)).mpr hs.2
    have horth : ⟪s • e,w⟫_ℝ=0 := by rw [real_inner_smul_left,hw,mul_zero]
    have hn := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,he,mul_one] at hn
    have hp := mul_nonneg hh.le (show 0≤2-h by linarith)
    nlinarith only [hn,hs2,hw2,hp]
  have hM := axial_cylinder_relative_mass_le T hTfin e he (1-h/2) (1-(h/2)/2)
    r (by linarith) hr hsub
  rw [show (1-(h/2)/2)-(1-h/2)=h/4 by ring] at hM
  have hM' : (h/8)*r^(Module.finrank ℝ E-1) ≤
      (volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1) := by
    nlinarith only [hM]
  exact cylinder_square_power_lower hd hh.le hr
    (show h/32≤h/8 by linarith) (show h/32≤r^2 by rw [hr2]; linarith) hM'

theorem convex_outer_weighted_cylinder_mass
    (K : Set E) (hcv : Convex ℝ K)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hInner : closedBall (0:E) (1-h/2) ⊆ K)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (x : E) (hx : x∈K) (hxN : 1+h<‖x‖) :
    let T := (K\closedBall (0:E) 1) ∩ {z : E | 1+h/2≤‖z‖^2}
    (h/32)^(Module.finrank ℝ E+1) ≤
      ((volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1))^2 := by
  dsimp only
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
  let T := (K\B) ∩ {z : E | 1+h/2≤‖z‖^2}
  have hBfin : (volume : Measure E) B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : (volume : Measure E) K ≠ ∞ := hV.symm.trans_ne hBfin
  have hTfin : (volume : Measure E) T ≠ ∞ := measure_ne_top_of_subset (inter_subset_left.trans sdiff_subset) hKfin
  have hsub : ∀ s∈Icc (1+h/4) (1+h/2), ∀ w:E, ⟪e,w⟫_ℝ=0 → ‖w‖≤r →
    s • e+w∈T := by
    intro s hs w hw hwN
    have hw2 := pow_le_pow_left₀ (norm_nonneg _) hwN 2
    rw [hr2] at hw2
    refine ⟨convex_outer_axial_cylinder K hcv e he h (h/2) R hh hh1 (by positivity) le_rfl
      hInner hxN.le hx' s hs w hw hw2,?_⟩
    change 1+h/2≤‖s • e+w‖^2
    have hs0 : 0≤s := by linarith [hs.1]
    have hs2 : (1+h/4)^2≤s^2 := (sq_le_sq₀ (by linarith : 0≤1+h/4) hs0).mpr hs.1
    have horth : ⟪s • e,w⟫_ℝ=0 := by rw [real_inner_smul_left,hw,mul_zero]
    have hn := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,he,mul_one] at hn
    nlinarith only [hn,hs2,sq_nonneg h,sq_nonneg ‖w‖]
  have hM := axial_cylinder_relative_mass_le T hTfin e he (1+h/4) (1+h/2) r (by linarith) hr hsub
  rw [show (1+h/2)-(1+h/4)=h/4 by ring] at hM
  have hM' : (h/8)*r^(Module.finrank ℝ E-1) ≤
      (volume : Measure E).real T/(volume : Measure E).real B := by nlinarith only [hM]
  exact cylinder_square_power_lower hd hh.le hr
    (show h/32≤h/8 by linarith) (show h/32≤r^2 by rw [hr2]) hM'

#print axioms convex_missing_inner_weighted_cylinder_mass
#print axioms convex_outer_weighted_cylinder_mass
end ConvexDistancePolar
