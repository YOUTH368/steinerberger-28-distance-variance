import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Filter
open scoped Topology

namespace ConvexDistancePolar

def threeBallInner (s : ℝ) : ℝ := 3/4+(1/2)*s-(1/20)*s^2
def threeBallOuter (s : ℝ) : ℝ := s^(1/2:ℝ)+(1/5)*s^(-1/2:ℝ)
def threeBallInnerSlope (s : ℝ) : ℝ := 1/2-(1/10)*s
def threeBallOuterSlope (s : ℝ) : ℝ := (1/2)*s^(-1/2:ℝ)-(1/10)*s^(-3/2:ℝ)

def threeBallSquaredRadiusFormula (s : ℝ) : ℝ :=
  if s ≤ 1 then threeBallInner s else threeBallOuter s

def threeBallSquaredRadiusSlope (s : ℝ) : ℝ :=
  if s ≤ 1 then threeBallInnerSlope s else threeBallOuterSlope s

theorem threeBallInner_hasDerivAt (s : ℝ) :
    HasDerivAt threeBallInner (threeBallInnerSlope s) s := by
  have hl := (hasDerivAt_const s (3/4:ℝ)).add ((hasDerivAt_id s).const_mul (1/2:ℝ))
  have hr := ((hasDerivAt_id s).pow 2).const_mul (1/20:ℝ)
  unfold threeBallInner
  refine (hl.sub hr).congr_deriv ?_
  unfold threeBallInnerSlope
  simp only [id_eq]
  ring

theorem threeBallOuter_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt threeBallOuter (threeBallOuterSlope s) s := by
  have hl := Real.hasDerivAt_rpow_const (p := (1/2:ℝ)) (Or.inl hs.ne')
  have hr := (Real.hasDerivAt_rpow_const (p := (-1/2:ℝ)) (Or.inl hs.ne')).const_mul (1/5:ℝ)
  unfold threeBallOuter
  refine (hl.add hr).congr_deriv ?_
  unfold threeBallOuterSlope
  rw [show (1/2:ℝ)-1 = -1/2 by norm_num, show (-1/2:ℝ)-1 = -3/2 by norm_num]
  ring

theorem threeBallOuterSlope_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt threeBallOuterSlope ((3/20-s/4)*s^(-5/2:ℝ)) s := by
  have hl := (Real.hasDerivAt_rpow_const (p := (-1/2:ℝ)) (Or.inl hs.ne')).const_mul (1/2:ℝ)
  have hr := (Real.hasDerivAt_rpow_const (p := (-3/2:ℝ)) (Or.inl hs.ne')).const_mul (1/10:ℝ)
  unfold threeBallOuterSlope
  refine (hl.sub hr).congr_deriv ?_
  rw [show (-1/2:ℝ)-1 = -3/2 by norm_num, show (-3/2:ℝ)-1 = -5/2 by norm_num,
    show s^(-3/2:ℝ) = s*s^(-5/2:ℝ) from by
      rw [show (-3/2:ℝ) = 1 + (-5/2:ℝ) by norm_num, Real.rpow_add hs, Real.rpow_one]]
  ring

theorem threeBallSquaredRadiusFormula_eq_inner {s : ℝ} (hs : s ≤ 1) :
    threeBallSquaredRadiusFormula s = threeBallInner s := by
  rw [threeBallSquaredRadiusFormula, if_pos hs]

theorem threeBallSquaredRadiusFormula_eq_outer {s : ℝ} (hs : 1 ≤ s) :
    threeBallSquaredRadiusFormula s = threeBallOuter s := by
  rcases hs.eq_or_lt with rfl | h
  · norm_num [threeBallSquaredRadiusFormula, threeBallInner, threeBallOuter, Real.one_rpow]
  · rw [threeBallSquaredRadiusFormula, if_neg h.not_ge]

theorem threeBallSquaredRadiusSlope_eq_inner {s : ℝ} (hs : s ≤ 1) :
    threeBallSquaredRadiusSlope s = threeBallInnerSlope s := by
  rw [threeBallSquaredRadiusSlope, if_pos hs]

theorem threeBallSquaredRadiusSlope_eq_outer {s : ℝ} (hs : 1 ≤ s) :
    threeBallSquaredRadiusSlope s = threeBallOuterSlope s := by
  rcases hs.eq_or_lt with rfl | h
  · norm_num [threeBallSquaredRadiusSlope, threeBallInnerSlope, threeBallOuterSlope, Real.one_rpow]
  · rw [threeBallSquaredRadiusSlope, if_neg h.not_ge]

theorem threeBallSquaredRadiusFormula_hasDerivAt (s : ℝ) :
    HasDerivAt threeBallSquaredRadiusFormula (threeBallSquaredRadiusSlope s) s := by
  rcases lt_trichotomy s 1 with hl | he | hr
  · rw [threeBallSquaredRadiusSlope_eq_inner hl.le]
    apply (threeBallInner_hasDerivAt s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with y hy
    exact threeBallSquaredRadiusFormula_eq_inner hy.le
  · subst s
    have hp : (0:ℝ) < 1 := zero_lt_one
    have hL : HasDerivWithinAt threeBallSquaredRadiusFormula (threeBallSquaredRadiusSlope 1)
        (Iic 1) 1 := by
      rw [threeBallSquaredRadiusSlope_eq_inner le_rfl]
      exact (threeBallInner_hasDerivAt 1).hasDerivWithinAt.congr_of_mem
        (fun _ hy => threeBallSquaredRadiusFormula_eq_inner hy) (mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt threeBallSquaredRadiusFormula (threeBallSquaredRadiusSlope 1)
        (Ici 1) 1 := by
      rw [threeBallSquaredRadiusSlope_eq_outer le_rfl]
      exact (threeBallOuter_hasDerivAt hp).hasDerivWithinAt.congr_of_mem
        (fun _ hy => threeBallSquaredRadiusFormula_eq_outer hy) (mem_Ici.mpr le_rfl)
    have h := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [threeBallSquaredRadiusSlope_eq_outer hr.le]
    apply (threeBallOuter_hasDerivAt (zero_lt_one.trans hr)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy
    exact threeBallSquaredRadiusFormula_eq_outer hy.le

theorem threeBallSquaredRadiusSlope_antitone : Antitone threeBallSquaredRadiusSlope := by
  have hL : AntitoneOn threeBallSquaredRadiusSlope (Iic 1) := by
    intro x hx y hy hxy
    rw [threeBallSquaredRadiusSlope_eq_inner hx, threeBallSquaredRadiusSlope_eq_inner hy]
    unfold threeBallInnerSlope
    linarith
  have hOut : AntitoneOn threeBallOuterSlope (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro x hx
      exact (threeBallOuterSlope_hasDerivAt (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (threeBallOuterSlope_hasDerivAt (zero_lt_one.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have h1 : 1 ≤ x := interior_subset hx
      have h0 : 0 < x := zero_lt_one.trans_le h1
      rw [(threeBallOuterSlope_hasDerivAt h0).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h0.le _)
  have hR : AntitoneOn threeBallSquaredRadiusSlope (Ici 1) := by
    intro x hx y hy hxy
    rw [threeBallSquaredRadiusSlope_eq_outer hx, threeBallSquaredRadiusSlope_eq_outer hy]
    exact hOut hx hy hxy
  exact hL.Iic_union_Ici hR

/-- The explicit normalized 3-ball potential is concave in squared radius. -/
theorem threeBallSquaredRadiusFormula_concave : ConcaveOn ℝ (Ici 0) threeBallSquaredRadiusFormula := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
  · intro x _
    exact (threeBallSquaredRadiusFormula_hasDerivAt x).continuousAt.continuousWithinAt
  · intro x _
    exact (threeBallSquaredRadiusFormula_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x _ y _ hxy
    rw [(threeBallSquaredRadiusFormula_hasDerivAt x).deriv,
      (threeBallSquaredRadiusFormula_hasDerivAt y).deriv]
    exact threeBallSquaredRadiusSlope_antitone hxy

theorem threeBallSquaredRadiusFormula_eq_sqrt {s : ℝ} (hs : 0 ≤ s) :
    threeBallSquaredRadiusFormula s =
      if s ≤ 1 then 3/4+s/2-s^2/20 else Real.sqrt s+1/(5*Real.sqrt s) := by
  by_cases h : s ≤ 1
  · rw [if_pos h, threeBallSquaredRadiusFormula_eq_inner h]
    unfold threeBallInner
    ring
  · rw [if_neg h, threeBallSquaredRadiusFormula_eq_outer (le_of_not_ge h)]
    unfold threeBallOuter
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hs, ← Real.sqrt_eq_rpow]
    ring

#print axioms threeBallSquaredRadiusFormula_hasDerivAt
#print axioms threeBallSquaredRadiusFormula_concave
#print axioms threeBallSquaredRadiusFormula_eq_sqrt

end ConvexDistancePolar

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceDThree

abbrev Space := WithLp 2 (ℂ × ℝ)
abbrev toSpace := @WithLp.toLp 2 (ℂ × ℝ)

theorem slice_mem_unit_ball (z : ℂ) (t : ℝ) :
    toSpace (z,t) ∈ ball (0:Space) 1 ↔
      t ∈ Ioo (-1:ℝ) 1 ∧ z ∈ ball (0:ℂ) (Real.sqrt (1-t^2)) := by
  have hn : ‖toSpace (z,t)‖^2 = ‖z‖^2 + t^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z‖^2 + ‖t‖^2 = ‖z‖^2 + t^2
    rw [Real.norm_eq_abs, sq_abs]
  simp only [mem_ball, dist_zero_right, mem_Ioo, Real.lt_sqrt (norm_nonneg z)]
  constructor
  · intro h
    have hs : ‖toSpace (z,t)‖^2 < 1 := by nlinarith [norm_nonneg (toSpace (z,t))]
    rw [hn] at hs
    have ht : t^2 < 1 := by nlinarith [sq_nonneg ‖z‖]
    have ht' : |t| < 1 := by nlinarith [abs_nonneg t, sq_abs t]
    exact ⟨abs_lt.mp ht', by linarith⟩
  · rintro ⟨_,hz⟩
    have hs : ‖toSpace (z,t)‖^2 < 1 := by rw [hn]; linarith
    nlinarith [norm_nonneg (toSpace (z,t))]

/-- Slicing the open Euclidean three-ball at real height t produces the open
complex disk of radius sqrt(1-t²). The formula includes the exact volume
preserving product normalization. -/
theorem volume_integral_unit_ball_slices (f : Space → ℝ) (hf : Continuous f) :
    (∫ p in ball (0:Space) 1, f p) =
      ∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)), f (toSpace (z,t)) := by
  let g := toSpace
  let B := g ⁻¹' ball (0:Space) 1
  let K := closedBall (0:ℂ) 1 ×ˢ Icc (-1:ℝ) 1
  have hgp : MeasurePreserving g (volume : Measure (ℂ×ℝ)) (volume : Measure Space) :=
    WithLp.volume_preserving_toLp ℂ ℝ
  have hB : MeasurableSet B := hgp.measurable isOpen_ball.measurableSet
  have hF : Continuous (fun p : ℂ×ℝ => f (g p)) := hf.comp (WithLp.prod_continuous_toLp 2 ℂ ℝ)
  have hBK : B ⊆ K := by
    intro p hp
    obtain ⟨ht,hz⟩ := (slice_mem_unit_ball p.1 p.2).mp hp
    have hz' : ‖p.1‖^2 < 1-p.2^2 :=
      (Real.lt_sqrt (norm_nonneg _)).mp (by simpa only [mem_ball, dist_zero_right] using hz)
    have hz'' : ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg p.1, sq_nonneg p.2]
    exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hz'', ⟨ht.1.le,ht.2.le⟩⟩
  have hI : Integrable (B.indicator (fun p => f (g p))) (volume : Measure (ℂ×ℝ)) :=
    (integrable_indicator_iff hB).mpr
      ((hF.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set hBK)
  have hIP : Integrable (B.indicator (fun p => f (g p))) ((volume : Measure ℂ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hI
  rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet, ← hgp.map_eq,
    integral_map hgp.measurable.aemeasurable (hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)]
  have hEq : (∫ p : ℂ×ℝ, (ball (0:Space) 1).indicator f (g p)) =
      ∫ p : ℂ×ℝ, B.indicator (fun p => f (g p)) p := by
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun p => ?_)
    change (ball (0:Space) 1).indicator f (g p) = B.indicator (fun p => f (g p)) p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show g p ∈ ball (0:Space) 1 from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show g p ∉ ball (0:Space) 1 from hp)]
  rw [hEq, Measure.volume_eq_prod, integral_prod_symm _ hIP,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    have hiff : (z,t) ∈ B ↔ z ∈ ball (0:ℂ) (Real.sqrt (1-t^2)) :=
      (slice_mem_unit_ball z t).trans (by simp [ht])
    change B.indicator (fun p => f (g p)) (z,t) =
      (ball (0:ℂ) (Real.sqrt (1-t^2))).indicator (fun z => f (toSpace (z,t))) z
    by_cases hz : z ∈ ball (0:ℂ) (Real.sqrt (1-t^2))
    · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]
  · rw [indicator_of_notMem ht]
    have hZ (z : ℂ) : (z,t) ∉ B := fun hp => ht ((slice_mem_unit_ball z t).mp hp).1
    simp only [indicator_of_notMem (hZ _), integral_zero]

end VarianceDThree
#print axioms VarianceDThree.volume_integral_unit_ball_slices


open MeasureTheory Set intervalIntegral
namespace VarianceDThree

theorem axial_power_integral {r : ℝ} (hr : 0 < r) :
    (∫ z in (-1:ℝ)..1, (1+r^2-2*r*z)^(3/2:ℝ)) =
      ((r+1)^5 - |r-1|^5)/(5*r) := by
  let F (z : ℝ) := -((1+r^2-2*r*z)^(5/2:ℝ))/(5*r)
  have hd (z : ℝ) : HasDerivAt F ((1+r^2-2*r*z)^(3/2:ℝ)) z := by
    have hlin : HasDerivAt (fun z : ℝ => 1+r^2-2*r*z) (-2*r) z := by
      convert (((hasDerivAt_id z).const_mul (2*r)).const_sub (1+r^2)) using 1 <;> try rfl
      ring
    have hh := ((hlin.rpow_const (p := (5/2:ℝ)) (Or.inr (by norm_num))).neg).div_const (5*r)
    convert hh using 1 <;> try rfl
    rw [show (5/2:ℝ)-1 = 3/2 by norm_num]
    field_simp
  have hInt : IntervalIntegrable (fun z : ℝ => (1+r^2-2*r*z)^(3/2:ℝ)) volume (-1) 1 := by
    have hc : Continuous (fun z : ℝ => 1+r^2-2*r*z) := by fun_prop
    exact (hc.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hInt]
  have hs (t : ℝ) : (t^2)^(5/2:ℝ) = |t|^5 := by
    rw [show (5/2:ℝ) = (1/2:ℝ)*5 by ring, Real.rpow_mul (sq_nonneg t), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    simp
  unfold F
  rw [show (1+r^2-2*r*1) = (r-1)^2 by ring, show (1+r^2-2*r*(-1)) = (r+1)^2 by ring,
    hs, hs, abs_of_pos (show 0 < r+1 by linarith)]
  ring

theorem integral_abs_cube_of_above {a b r : ℝ} (hab : a ≤ b) (ha : r ≤ a) :
    (∫ z in a..b, |z-r|^3) = ((b-r)^4-(a-r)^4)/4 := by
  have hEq : (∫ z in a..b, |z-r|^3) = ∫ z in a..b, (z-r)^3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    change |z-r|^3 = (z-r)^3
    rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hz.1))]
  rw [hEq]
  let F (z : ℝ) := (z-r)^4/4
  have hd (z : ℝ) : HasDerivAt F ((z-r)^3) z := by
    have hh := ((((hasDerivAt_id z).sub_const r).fun_pow 4).div_const 4)
    convert hh using 1 <;> try rfl
    norm_num
  have hI : IntervalIntegrable (fun z : ℝ => (z-r)^3) volume a b := by
    have hc : Continuous (fun z : ℝ => (z-r)^3) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hI]
  unfold F
  ring

theorem integral_abs_cube_of_below {a b r : ℝ} (hab : a ≤ b) (hb : b ≤ r) :
    (∫ z in a..b, |z-r|^3) = ((r-a)^4-(r-b)^4)/4 := by
  have hEq : (∫ z in a..b, |z-r|^3) = ∫ z in a..b, (r-z)^3 := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    change |z-r|^3 = (r-z)^3
    rw [abs_of_nonpos (sub_nonpos.mpr (hz.2.trans hb)), neg_sub]
  rw [hEq]
  let F (z : ℝ) := -((r-z)^4)/4
  have hd (z : ℝ) : HasDerivAt F ((r-z)^3) z := by
    have hh := (((((hasDerivAt_id z).const_sub r).fun_pow 4).neg).div_const 4)
    convert hh using 1 <;> try rfl
    norm_num
  have hI : IntervalIntegrable (fun z : ℝ => (r-z)^3) volume a b := by
    have hc : Continuous (fun z : ℝ => (r-z)^3) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hI]
  unfold F
  ring

/-- Scalar evaluation of the axial integral obtained from slicing the uniform
three-dimensional ball into planar disks. This theorem does not itself prove the slicing identity. -/
theorem ball_axial_integral_formula {r : ℝ} (hr : 0 < r) :
    (1/2:ℝ) * (∫ z in (-1:ℝ)..1, (1+r^2-2*r*z)^(3/2:ℝ) - |z-r|^3) =
      if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r) := by
  have hi₁ : IntervalIntegrable (fun z : ℝ => (1+r^2-2*r*z)^(3/2:ℝ)) volume (-1) 1 := by
    have hc : Continuous (fun z : ℝ => 1+r^2-2*r*z) := by fun_prop
    exact (hc.rpow_const (fun _ => Or.inr (by norm_num))).intervalIntegrable _ _
  have hc : Continuous (fun z : ℝ => |z-r|^3) := by fun_prop
  rw [intervalIntegral.integral_sub hi₁ (hc.intervalIntegrable _ _), axial_power_integral hr]
  split_ifs with h
  · have hneg : (-1:ℝ) ≤ r := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) r)
        (hc.intervalIntegrable r 1), integral_abs_cube_of_below hneg le_rfl,
      integral_abs_cube_of_above h le_rfl, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp
    ring
  · have h' : (1:ℝ) ≤ r := le_of_not_ge h
    rw [integral_abs_cube_of_below (by norm_num) h', abs_of_nonneg (sub_nonneg.mpr h')]
    field_simp
    ring

end VarianceDThree
#print axioms VarianceDThree.ball_axial_integral_formula


open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree

theorem weighted_radial_complex_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : ℂ in ball 0 R, f ‖z‖) =
      2*Real.pi * ∫ u : ℝ in (0:ℝ)..R, u*f u := by
  have hv : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    simp [measureReal_def, Complex.volume_ball]
  let F := (Iio R).indicator f
  have hEq : (∫ z : ℂ in ball 0 R, f ‖z‖) = ∫ z : ℂ, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : ℂ => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:ℂ) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:ℂ) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, Complex.finrank_real_complex, hv]
  norm_num only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u * F u) = (∫ u : ℝ in (0:ℝ)..R, u*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u*F u = (Iio R).indicator (fun u => u*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI, ← mul_assoc]

theorem weighted_sqrt_planar_radius_integral (a : ℝ) {R : ℝ} :
    (∫ u in (0:ℝ)..R, u*Real.sqrt (u^2+a^2)) =
      ((R^2+a^2)^(3/2:ℝ)-|a|^3)/3 := by
  let F (u : ℝ) := ((u^2+a^2)^(3/2:ℝ))/3
  have hd (u : ℝ) : HasDerivAt F (u*Real.sqrt (u^2+a^2)) u := by
    have hu := ((hasDerivAt_id u).fun_pow 2).add_const (a^2)
    have h := (hu.rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))).div_const 3
    convert h using 1 <;> try rfl
    norm_num [Real.sqrt_eq_rpow]
    ring
  have hC : Continuous (fun u : ℝ => u*Real.sqrt (u^2+a^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hC.intervalIntegrable _ _)]
  have hpow : (a^2)^(3/2:ℝ) = |a|^3 := by
    rw [show (3/2:ℝ) = (1/2:ℝ)*3 by ring, Real.rpow_mul (sq_nonneg a), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq_eq_abs]
    simp
  unfold F
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, hpow]
  ring

end VarianceDThree
#print axioms VarianceDThree.weighted_radial_complex_ball_integral
#print axioms VarianceDThree.weighted_sqrt_planar_radius_integral


open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree

noncomputable def axis (r : ℝ) : Space := toSpace (0,r)

theorem norm_axis_sub_toSpace (r t : ℝ) (z : ℂ) :
    ‖axis r-toSpace (z,t)‖ = Real.sqrt (‖z‖^2+(r-t)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (axis r-toSpace (z,t)))]
  congr 1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:ℂ)-z‖^2+‖r-t‖^2 = ‖z‖^2+(r-t)^2
  simp [Real.norm_eq_abs, sq_abs]

theorem ball_axis_potential_raw (r : ℝ) :
    (∫ p : Space in ball 0 1, ‖axis r-p‖) =
     (2*Real.pi/3) * (∫ t in (-1:ℝ)..1, (1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
  rw [volume_integral_unit_ball_slices _ (by fun_prop)]
  have hEq :
      (∫ t : ℝ in Ioo (-1:ℝ) 1, ∫ z : ℂ in ball (0:ℂ) (Real.sqrt (1-t^2)),
        ‖axis r-toSpace (z,t)‖) =
       ∫ t : ℝ in Ioo (-1:ℝ) 1, (2*Real.pi/3) * ((1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp_rw [norm_axis_sub_toSpace]
    rw [weighted_radial_complex_ball_integral (fun u : ℝ => Real.sqrt (u^2+(r-t)^2))
      (Real.sqrt_nonneg _), weighted_sqrt_planar_radius_integral]
    have hrad : (Real.sqrt (1-t^2))^2+(r-t)^2=1+r^2-2*r*t := by
      have h' : |t| < 1 := abs_lt.mpr ht
      have ht' : t^2 < 1 := by nlinarith [abs_nonneg t, sq_abs t]
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1-t^2)]
      ring
    rw [hrad, abs_sub_comm t r]
    ring
  rw [hEq, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    restrict_Ioo_eq_restrict_Ioc]

theorem finrank_space : Module.finrank ℝ Space = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ×ℝ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex, Module.finrank_self]
  
theorem volume_ball_three_unit : (volume : Measure Space) (ball 0 1) =
    ENNReal.ofReal (4*Real.pi/3) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) finrank_space]
  norm_num [finrank_space, Nat.doubleFactorial]
  congr 1
  ring

end VarianceDThree

#print axioms VarianceDThree.ball_axis_potential_raw
#print axioms VarianceDThree.volume_ball_three_unit

open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace VarianceDThree
theorem weighted_radial_three_ball_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z : Space in ball 0 R, f ‖z‖) =
      4*Real.pi * ∫ u : ℝ in (0:ℝ)..R, u^2*f u := by
  have hv : (volume : Measure Space).real (ball 0 1) = 4*Real.pi/3 := by
    rw [measureReal_def, volume_ball_three_unit, ENNReal.toReal_ofReal (by positivity)]
  let F := (Iio R).indicator f
  have hEq : (∫ z : Space in ball 0 R, f ‖z‖) = ∫ z : Space, F ‖z‖ := by
    rw [← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall (fun z => ?_)
    change (ball 0 R).indicator (fun z : Space => f ‖z‖) z = (Iio R).indicator f ‖z‖
    have hz : z ∈ ball (0:Space) R ↔ ‖z‖ ∈ Iio R := by
      simp only [mem_ball, dist_zero_right, mem_Iio]
    by_cases h : z ∈ ball (0:Space) R
    · rw [indicator_of_mem h, indicator_of_mem (hz.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hz.mpr h)]
  rw [hEq, integral_fun_norm_addHaar volume F, finrank_space, hv]
  norm_num only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hI : (∫ u : ℝ in Ioi 0, u^2 * F u) = (∫ u : ℝ in (0:ℝ)..R, u^2*f u) := by
    have hh : (∫ u : ℝ in Ioi (0:ℝ), u^2*F u) =
        ∫ u : ℝ in Ioi (0:ℝ), (Iio R).indicator (fun u => u^2*f u) u := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      change u^2*F u = (Iio R).indicator (fun u => u^2*f u) u
      by_cases h : u ∈ Iio R
      · rw [show F u = f u from indicator_of_mem h _, indicator_of_mem h]
      · rw [show F u = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
    rw [hh, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_of_le hR, restrict_Ioo_eq_restrict_Ioc]
  rw [hI]
  ring


noncomputable def normalizedBallThree : Measure Space :=
  (ENNReal.ofReal (4*Real.pi/3))⁻¹ • volume.restrict (ball (0:Space) 1)

theorem radial_integral_normalized_ball_three (f : ℝ → ℝ) :
    (∫ z : Space, f ‖z‖ ∂normalizedBallThree) = 3 * (∫ u in (0:ℝ)..1, u^2*f u) := by
  rw [normalizedBallThree, MeasureTheory.integral_smul_measure, weighted_radial_three_ball_integral _ zero_le_one]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity), smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem radial_moment_normalized_ball_three (n : ℕ) :
    (∫ z : Space, ‖z‖^n ∂normalizedBallThree) = 3 / ((n:ℝ)+3) := by
  rw [radial_integral_normalized_ball_three (fun u : ℝ => u^n)]
  simp_rw [← pow_add]
  rw [integral_pow]
  norm_num
  congr 1
  ring

/-- Exact distance potential of the normalized three-ball at an axial point. -/
theorem normalized_ball_three_axis_potential {r : ℝ} (hr : 0 ≤ r) :
    (∫ p : Space, ‖axis r-p‖ ∂normalizedBallThree) =
      if r ≤ 1 then 3/4+r^2/2-r^4/20 else r+1/(5*r) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hAx : axis 0 = 0 := rfl
    rw [hAx]
    simp only [zero_sub, norm_neg]
    have h := radial_moment_normalized_ball_three 1
    norm_num at h ⊢
    exact h
  · have heq : (∫ p : Space, ‖axis r-p‖ ∂normalizedBallThree) =
        (1/2:ℝ) * (∫ t in (-1:ℝ)..1, (1+r^2-2*r*t)^(3/2:ℝ)-|t-r|^3) := by
      rw [normalizedBallThree, MeasureTheory.integral_smul_measure, ball_axis_potential_raw]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (show 0 ≤ 4*Real.pi/3 by positivity), smul_eq_mul]
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq, ball_axial_integral_formula hp]

end VarianceDThree
#print axioms VarianceDThree.radial_moment_normalized_ball_three
#print axioms VarianceDThree.normalized_ball_three_axis_potential

namespace ConvexDistancePolar

open Set Metric MeasureTheory

theorem threeBallActualAxialPotential_concave :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun s : ℝ =>
      ∫ p : VarianceDThree.Space, ‖VarianceDThree.axis (Real.sqrt s) - p‖ ∂VarianceDThree.normalizedBallThree) := by
  apply threeBallSquaredRadiusFormula_concave.congr
  intro s hs
  have hs0 : 0 ≤ s := hs
  change threeBallSquaredRadiusFormula s =
    (∫ p : VarianceDThree.Space, ‖VarianceDThree.axis (Real.sqrt s) - p‖ ∂VarianceDThree.normalizedBallThree)
  rw [threeBallSquaredRadiusFormula_eq_sqrt hs0,
    VarianceDThree.normalized_ball_three_axis_potential (Real.sqrt_nonneg s)]
  have hcond : Real.sqrt s ≤ 1 ↔ s ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one, one_pow]
  have h4 : (Real.sqrt s)^4 = s^2 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hs0]
  simp only [hcond, Real.sq_sqrt hs0, h4]

theorem normalizedBallThree_eq_closed_restriction :
    VarianceDThree.normalizedBallThree =
      ((volume : Measure VarianceDThree.Space) (closedBall 0 1))⁻¹ •
        volume.restrict (closedBall 0 1 : Set VarianceDThree.Space) := by
  let μ := (volume : Measure VarianceDThree.Space)
  have hae : ball (0 : VarianceDThree.Space) 1 =ᵐ[μ] closedBall 0 1 := by
    rw [ae_eq_set, sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
    refine ⟨rfl, measure_mono_null ?_ (Measure.addHaar_sphere μ (0 : VarianceDThree.Space) 1)⟩
    intro x hx
    exact le_antisymm hx.1 (le_of_not_gt hx.2)
  have hval : μ (ball 0 1) = μ (closedBall 0 1) := measure_congr hae
  rw [VarianceDThree.normalizedBallThree, ← VarianceDThree.volume_ball_three_unit]
  change (μ (ball 0 1))⁻¹ • μ.restrict (ball 0 1) =
      (μ (closedBall 0 1))⁻¹ • μ.restrict (closedBall 0 1)
  rw [hval, Measure.restrict_congr_set hae]

/-- The axial potential of the actual closed normalized three-ball, indexed
by squared radius. -/
theorem threeBallActualClosedAxialPotential_concave :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun s : ℝ =>
      ∫ p : VarianceDThree.Space, ‖VarianceDThree.axis (Real.sqrt s) - p‖
        ∂(((volume : Measure VarianceDThree.Space) (closedBall 0 1))⁻¹ •
          volume.restrict (closedBall 0 1 : Set VarianceDThree.Space))) := by
  rw [← normalizedBallThree_eq_closed_restriction]
  exact threeBallActualAxialPotential_concave

#print axioms threeBallActualAxialPotential_concave
#print axioms normalizedBallThree_eq_closed_restriction
#print axioms threeBallActualClosedAxialPotential_concave

end ConvexDistancePolar
