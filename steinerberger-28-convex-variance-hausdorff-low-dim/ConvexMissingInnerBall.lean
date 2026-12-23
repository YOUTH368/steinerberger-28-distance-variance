/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A real convex body missing a point of radius at most 1-h misses an
actual closed Euclidean ball of radius h/2 inside the unit ball. -/
theorem convex_missing_inner_cap_ball (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (h : ℝ) (_hh : 0<h) (hh1 : h≤1)
    (y : E) (hy : ‖y‖ ≤ 1-h) (hyn : y ∉ K) :
    ∃ c : E, closedBall c (h/2) ⊆ closedBall (0:E) 1 \ K := by
  obtain ⟨f,u,hlt,huy⟩ := geometric_hahn_banach_closed_point hcv hK hyn
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hdual (z : E) : ⟪w,z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro hw
    obtain ⟨z,hz⟩ := hne
    have h1 := hlt z hz
    rw [← hdual z,hw,inner_zero_left] at h1
    rw [← hdual y,hw,inner_zero_left] at huy
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let e := ‖w‖⁻¹ • w
  have heN : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hwpos.le),inv_mul_cancel₀ hwpos.ne']
  have heinner (z : E) : ⟪e,z⟫_ℝ = ‖w‖⁻¹*f z := by
    unfold e
    rw [real_inner_smul_left,hdual]
  have hsup (z : E) (hz : z ∈ K) : ⟪e,z⟫_ℝ < 1-h := by
    rw [heinner]
    have hzlt := (hlt z hz).trans huy
    calc
      _ < ‖w‖⁻¹*f y := mul_lt_mul_of_pos_left hzlt (inv_pos.mpr hwpos)
      _ = ⟪e,y⟫_ℝ := (heinner y).symm
      _ ≤ ‖e‖*‖y‖ := real_inner_le_norm _ _
      _ ≤ _ := by rw [heN,one_mul]; exact hy
  let c := (1-h/2) • e
  have hcN : ‖c‖=1-h/2 := by
    unfold c
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-h/2),heN,mul_one]
  have hcinner : ⟪e,c⟫_ℝ = 1-h/2 := by
    unfold c
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,heN]
    ring
  refine ⟨c,?_⟩
  intro z hz
  have hzdist : ‖z-c‖ ≤ h/2 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have hzN : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ = ‖(z-c)+c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-c‖+‖c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hZ : 1-h ≤ ⟪e,z⟫_ℝ := by
    have hcauchy := (abs_le.mp (abs_real_inner_le_norm e (z-c))).1
    rw [heN,one_mul,inner_sub_right,hcinner] at hcauchy
    linarith
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hzN,
    fun hzK => (not_lt_of_ge hZ) (hsup z hzK)⟩

/-- A closed ball in a missing set gives a lower bound on its volume
fraction against the unit ball. -/
theorem relative_missing_mass_of_ball (S : Set E) (hfin : (volume : Measure E) S ≠ ∞)
    (c : E) (r : ℝ) (hr : 0 ≤ r) (hsub : closedBall c r ⊆ S) :
    r ^ Module.finrank ℝ E ≤ (volume : Measure E).real S /
      (volume : Measure E).real (closedBall (0:E) 1) := by
  have hb : 0 < (volume : Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  apply (le_div_iff₀ hb).mpr
  have hm := measureReal_mono (μ:=(volume : Measure E)) hsub hfin
  rw [Measure.addHaar_real_closedBall' (volume : Measure E) c hr] at hm
  exact hm

theorem convex_inner_ball_of_small_deficit (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (h : ℝ) (hh : 0<h) (hh1 : h≤1)
    (hδ : (volume : Measure E).real (closedBall (0:E) 1 \ K) /
        (volume : Measure E).real (closedBall (0:E) 1) < (h/2)^Module.finrank ℝ E) :
    closedBall (0:E) (1-h) ⊆ K := by
  intro y hy
  by_contra! hyn
  have hyN : ‖y‖ ≤ 1-h := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  obtain ⟨c,hsub⟩ := convex_missing_inner_cap_ball K hK hcv hne h hh hh1 y hyN hyn
  have hfin : (volume : Measure E) (closedBall (0:E) 1 \ K) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  exact (not_le_of_gt hδ) (relative_missing_mass_of_ball _ hfin c (h/2) (by positivity) hsub)

#print axioms convex_missing_inner_cap_ball
#print axioms relative_missing_mass_of_ball
#print axioms convex_inner_ball_of_small_deficit
end ConvexDistancePolar
