/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option warningAsError true
open Set
namespace ShellScalar
noncomputable section

def w (x : ℝ) := Real.exp (-x)
def g (x : ℝ) := 1 + w x - 3 * (1 - w x) / x
def F (x : ℝ) := -(x ^ 2 * w x / (1 - w x) ^ 2) + x * w x / (1 - w x) -
  Real.log (1 - w x)

theorem w_pos (x : ℝ) : 0 < w x := Real.exp_pos _
theorem w_lt_one {x : ℝ} (hx : 0 < x) : w x < 1 := by
  simpa [w] using (Real.exp_lt_exp.mpr (show -x < 0 by linarith))
theorem w_deriv (x : ℝ) : HasDerivAt w (-w x) x := by
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  change HasDerivAt w (Real.exp (-x) * (-1)) x at h
  simpa only [mul_neg, mul_one, w] using h

theorem g_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt g (-w x + 3 * (1 - (1 + x) * w x) / x ^ 2) x := by
  have h := (((hasDerivAt_const x (1 : ℝ)).add (w_deriv x)).sub
    (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_const x (1 : ℝ)).sub (w_deriv x))).div
      (hasDerivAt_id x) hx.ne'))
  change HasDerivAt g _ x at h
  refine h.congr_deriv ?_
  simp [Pi.mul_apply, Pi.sub_apply]
  field_simp [hx.ne']
  ring
theorem g_deriv_lower {x : ℝ} (hx : 0 < x) : w x / 2 ≤ deriv g x := by
  have hw := w_pos x
  have he := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx.le) hw.le
  have hmul : Real.exp x * w x = 1 := by rw [w, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hmul] at he
  rw [(g_deriv hx).deriv]
  have hq : w x / 2 ≤ (1 - (1 + x) * w x) / x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hx)).2
    nlinarith only [he]
  linarith [show 3 * (1 - (1 + x) * w x) / x ^ 2 = 3 * ((1 - (1 + x) * w x) / x ^ 2) by ring]

theorem g_strict : StrictMonoOn g (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun _ hx => (g_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact lt_of_lt_of_le (div_pos (w_pos x) (by norm_num) : 0 < w x / 2) (g_deriv_lower hx)

theorem g_one : g 1 < 0 := by
  have he : 2 < Real.exp 1 := by linarith [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)]
  have hmul : Real.exp 1 * w 1 = 1 := by rw [w, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh := mul_lt_mul_of_pos_right he (w_pos 1)
  rw [hmul] at hh
  unfold g
  linarith
theorem g_three : 0 < g 3 := by
  unfold g
  linarith [w_pos 3]

theorem g_root : ∃ x ∈ Ioo (1 : ℝ) 3, g x = 0 := by
  have hc : ContinuousOn g (Icc 1 3) :=
    fun _ hx => (g_deriv (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
  have h : (0 : ℝ) ∈ Icc (g 1) (g 3) := ⟨g_one.le, g_three.le⟩
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3) hc h
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact g_one.ne hzero),
    lt_of_le_of_ne hx.2 (by rintro rfl; exact g_three.ne' hzero)⟩, hzero⟩

theorem F_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt F (w x * x ^ 2 / (1 - w x) ^ 3 * g x) x := by
  have hne : 1 - w x ≠ 0 := (sub_pos.mpr (w_lt_one hx)).ne'
  have hd := (hasDerivAt_const x (1 : ℝ)).sub (w_deriv x)
  have hl := (Real.hasDerivAt_log hne).comp x hd
  have h := (((((hasDerivAt_id x).pow 2).mul (w_deriv x)).div (hd.pow 2)
    (pow_ne_zero 2 hne)).neg.add (((hasDerivAt_id x).mul (w_deriv x)).div hd hne)).sub hl
  change HasDerivAt F _ x at h
  refine h.congr_deriv ?_
  simp [g, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp [hx.ne', hne]
  ring

theorem strict_minimum :
    ∃ x ∈ Ioo (1 : ℝ) 3, g x = 0 ∧ ∀ y : ℝ, 0 < y → y ≠ x → F x < F y := by
  obtain ⟨x, hx, hr⟩ := g_root
  have hx0 : 0 < x := zero_lt_one.trans hx.1
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn F (Icc a b) :=
    fun a _ ha _ hz => (F_deriv (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  refine ⟨x,hx,hr,?_⟩
  intro y hy hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn F (Icc y x) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc y x) (hcont _ _ hy)
      intro z hz
      rw [interior_Icc] at hz
      have hz0 : 0 < z := hy.trans hz.1
      have hgz := g_strict (show z ∈ Ioi 0 from hz0) (show x ∈ Ioi 0 from hx0) hz.2
      rw [hr] at hgz
      rw [(F_deriv hz0).deriv]
      have hp : 0 < w z * z ^ 2 / (1 - w z) ^ 3 :=
        div_pos (mul_pos (w_pos z) (pow_pos hz0 _)) (pow_pos (sub_pos.mpr (w_lt_one hz0)) _)
      exact mul_neg_of_pos_of_neg hp hgz
    exact hanti ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩ hlt
  · have hmono : StrictMonoOn F (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x y) (hcont _ _ hx0)
      intro z hz
      rw [interior_Icc] at hz
      have hz0 : 0 < z := hx0.trans hz.1
      have hgz := g_strict (show x ∈ Ioi 0 from hx0) (show z ∈ Ioi 0 from hz0) hz.1
      rw [hr] at hgz
      rw [(F_deriv hz0).deriv]
      have hp : 0 < w z * z ^ 2 / (1 - w z) ^ 3 :=
        div_pos (mul_pos (w_pos z) (pow_pos hz0 _)) (pow_pos (sub_pos.mpr (w_lt_one hz0)) _)
      exact mul_pos hp hgz
    exact hmono ⟨le_rfl,hgt.le⟩ ⟨hgt.le,le_rfl⟩ hgt


theorem w_anti {x y : ℝ} (h : x ≤ y) : w y ≤ w x :=
  Real.exp_le_exp.mpr (neg_le_neg h)

theorem g_slope {x y : ℝ} (hx : 1 ≤ x) (hy : y ≤ 3) (hxy : x ≤ y) :
    w 3 / 2 * (y - x) ≤ g y - g x := by
  let H : ℝ → ℝ := fun z => g z - (w 3 / 2) * z
  have hH : ∀ z : ℝ, 0 < z → HasDerivAt H
      ((-w z + 3 * (1 - (1 + z) * w z) / z ^ 2) - w 3 / 2) z := by
    intro z hz
    have hh := (g_deriv hz).sub ((hasDerivAt_id z).const_mul (w 3 / 2))
    change HasDerivAt H _ z at hh
    simpa only [mul_one] using hh
  have hm : MonotoneOn H (Icc 1 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hH z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hH z (zero_lt_one.trans hz.1)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hz0 := zero_lt_one.trans hz.1
      have hg := g_deriv_lower hz0
      rw [(g_deriv hz0).deriv] at hg
      rw [(hH z hz0).deriv]
      linarith [w_anti hz.2.le]
  have hh := hm ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy
  dsimp [H] at hh
  linarith

theorem F_factor_lower {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 3) :
    w 3 ≤ w z * z ^ 2 / (1 - w z) ^ 3 := by
  have hz0 := zero_lt_one.trans_le hz.1
  have ha := w_pos z
  have hb : 0 < 1 - w z := sub_pos.mpr (w_lt_one hz0)
  have hc : (1 - w z)^3 ≤ 1 := by
    have h : 1 - w z ≤ 1 := by linarith
    simpa using pow_le_pow_left₀ hb.le h 3
  apply (le_div_iff₀ (pow_pos hb 3)).2
  calc
    w 3 * (1 - w z)^3 ≤ w 3 * 1 :=
      mul_le_mul_of_nonneg_left hc (w_pos 3).le
    _ ≤ w z * z ^ 2 := by
      apply mul_le_mul (w_anti hz.2) (by nlinarith [hz.1, sq_nonneg (z - 1)])
        (by norm_num) ha.le

theorem F_quadratic_gap {r y : ℝ} (hr : r ∈ Icc (1 : ℝ) 3) (hy : y ∈ Icc (1 : ℝ) 3)
    (hroot : g r = 0) : w 3 ^ 2 / 4 * (y - r) ^ 2 ≤ F y - F r := by
  let D : ℝ → ℝ := fun z => F z - w 3 ^ 2 / 4 * (z - r) ^ 2
  have hd : ∀ z : ℝ, 0 < z → HasDerivAt D
      (w z * z ^ 2 / (1 - w z) ^ 3 * g z - (w 3 ^ 2 / 2) * (z - r)) z := by
    intro z hz
    have h := (F_deriv hz).sub ((((hasDerivAt_id z).sub_const r).pow 2).const_mul (w 3 ^ 2 / 4))
    change HasDerivAt D _ z at h
    refine h.congr_deriv ?_
    simp
    ring
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn D (Icc a b) :=
    fun a _ ha z hz => (hd z (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hW : 0 < w 3 := w_pos 3
  have hcoeff : 0 ≤ w 3 / 2 := by linarith
  have hcompare : D r ≤ D y := by
    rcases le_total r y with h | h
    · have hm : MonotoneOn D (Icc r y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont _ _ (zero_lt_one.trans_le hr.1))
        · intro z hz
          rw [interior_Icc] at hz
          exact (hd z (zero_lt_one.trans (hr.1.trans_lt hz.1))).differentiableAt.differentiableWithinAt
        intro z hz
        rw [interior_Icc] at hz
        have hz1 := hr.1.trans hz.1.le
        have hz3 := hz.2.le.trans hy.2
        have hs := g_slope hr.1 hz3 hz.1.le
        rw [hroot, sub_zero] at hs
        rw [(hd z (zero_lt_one.trans_le hz1)).deriv, sub_nonneg]
        calc
          (w 3 ^ 2 / 2) * (z - r) = w 3 * (w 3 / 2 * (z - r)) := by ring
          _ ≤ w z * z ^ 2 / (1 - w z) ^ 3 * g z :=
            mul_le_mul (F_factor_lower ⟨hz1,hz3⟩) hs
              (mul_nonneg hcoeff (sub_nonneg.mpr hz.1.le)) (hW.le.trans (F_factor_lower ⟨hz1,hz3⟩))
      exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
    · have hm : AntitoneOn D (Icc y r) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont _ _ (zero_lt_one.trans_le hy.1))
        · intro z hz
          rw [interior_Icc] at hz
          exact (hd z (zero_lt_one.trans (hy.1.trans_lt hz.1))).differentiableAt.differentiableWithinAt
        intro z hz
        rw [interior_Icc] at hz
        have hz1 := hy.1.trans hz.1.le
        have hz3 := hz.2.le.trans hr.2
        have hs := g_slope hz1 hr.2 hz.2.le
        rw [hroot] at hs
        rw [(hd z (zero_lt_one.trans_le hz1)).deriv, sub_nonpos]
        have hp : 0 ≤ w z * z ^ 2 / (1 - w z) ^ 3 :=
          hW.le.trans (F_factor_lower ⟨hz1,hz3⟩)
        have he := mul_le_mul (F_factor_lower ⟨hz1,hz3⟩) hs
          (mul_nonneg hcoeff (sub_nonneg.mpr hz.2.le)) hp
        nlinarith only [he]
      exact hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  dsimp [D] at hcompare
  simp only [sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero, sub_zero] at hcompare
  linarith

#print axioms ShellScalar.F_quadratic_gap
end
end ShellScalar
