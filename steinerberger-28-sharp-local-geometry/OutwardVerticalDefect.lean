/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace OutwardVerticalDefect

/-- The integral of distance from an endpoint over the interval between
two real points is half their squared separation. -/
theorem integral_abs_sub_endpoint (b z : ℝ) :
    (∫ t in min b z..max b z, |t-b|) = (z-b)^2/2 := by
  by_cases h : b≤z
  · rw [min_eq_left h,max_eq_right h]
    have hEq (t:ℝ) (ht:t∈uIcc b z) : |t-b|=t-b := by
      rw [uIcc_of_le h] at ht
      exact abs_of_nonneg (sub_nonneg.mpr ht.1)
    rw [intervalIntegral.integral_congr hEq,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),integral_id, intervalIntegral.integral_const]
    ring
  · have hz : z≤b := le_of_not_ge h
    rw [min_eq_right hz,max_eq_left hz]
    have hEq (t:ℝ) (ht:t∈uIcc z b) : |t-b|=b-t := by
      rw [uIcc_of_le hz] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      ring
    rw [intervalIntegral.integral_congr hEq,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,integral_id]
    ring

/-- Weighted vertical radial-defect sandwich in normalized coordinates.
The sphere root b obeys P(b)=0. No differentiability of the top graph z is needed. -/
theorem scaled_slice_sandwich {h u b z M : ℝ}
    (hh : 0≤h) (hsmall : h*M≤1/2)
    (hb : |b|≤M) (hz : |z|≤M)
    (hroot : 2*b+u^2+h*b^2=0) :
    (1-h*M)*(z-b)^2 ≤ (∫ t in min b z..max b z, |2*t+u^2+h*t^2|) ∧
    (∫ t in min b z..max b z, |2*t+u^2+h*t^2|) ≤ (1+h*M)*(z-b)^2 := by
  let I := Icc (min b z) (max b z)
  have hab : min b z≤max b z := (min_le_left _ _).trans (le_max_left _ _)
  have hpt (t : ℝ) (ht : t∈I) :
      (2-2*h*M)*|t-b| ≤ |2*t+u^2+h*t^2| ∧
      |2*t+u^2+h*t^2| ≤ (2+2*h*M)*|t-b| := by
    have htM : |t|≤M := by
      rw [abs_le] at hb hz ⊢
      exact ⟨(le_min hb.1 hz.1).trans ht.1,ht.2.trans (max_le hb.2 hz.2)⟩
    have habs := (abs_add_le t b).trans (add_le_add htM hb)
    have hsum := abs_le.mp habs
    have hLo := mul_le_mul_of_nonneg_left hsum.1 hh
    have hHi := mul_le_mul_of_nonneg_left hsum.2 hh
    have hfactor : 0≤2+h*(t+b) := by linarith
    have hEq : 2*t+u^2+h*t^2=(t-b)*(2+h*(t+b)) := by
      nlinarith only [hroot, show (t-b)*(2+h*(t+b)) =
        2*t+h*t^2-2*b-h*b^2 by ring]
    rw [hEq,abs_mul,abs_of_nonneg hfactor]
    constructor
    · rw [mul_comm (2-2*h*M)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [mul_comm (2+2*h*M)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hlow := intervalIntegral.integral_mono_on hab
    (show IntervalIntegrable (fun t:ℝ => (2-2*h*M)*|t-b|) volume (min b z) (max b z) by
      apply Continuous.intervalIntegrable; fun_prop)
    (show IntervalIntegrable (fun t:ℝ => |2*t+u^2+h*t^2|) volume (min b z) (max b z) by
      apply Continuous.intervalIntegrable; fun_prop)
    (fun t ht => (hpt t ht).1)
  have hupp := intervalIntegral.integral_mono_on hab
    (show IntervalIntegrable (fun t:ℝ => |2*t+u^2+h*t^2|) volume (min b z) (max b z) by
      apply Continuous.intervalIntegrable; fun_prop)
    (show IntervalIntegrable (fun t:ℝ => (2+2*h*M)*|t-b|) volume (min b z) (max b z) by
      apply Continuous.intervalIntegrable; fun_prop)
    (fun t ht => (hpt t ht).2)
  rw [intervalIntegral.integral_const_mul,integral_abs_sub_endpoint] at hlow hupp
  constructor <;> nlinarith only [hlow,hupp]

/-- Exact conversion from physical vertical distance to scaled vertical
coordinates, including the Jacobian and the radial-defect factor. -/
theorem physical_slice_eq_scaled {h u b z : ℝ} (hh : 0<h) :
    (∫ s in min (1+h*b) (1+h*z)..max (1+h*b) (1+h*z), |h*u^2+s^2-1|) =
      h^2*(∫ t in min b z..max b z, |2*t+u^2+h*t^2|) := by
  let f : ℝ → ℝ := fun s => |h*u^2+s^2-1|
  have hsub := intervalIntegral.smul_integral_comp_add_mul
    (a:=min b z) (b:=max b z) f h 1
  have hmin : 1+h*min b z=min (1+h*b) (1+h*z) := by
    rcases le_total b z with h | h
    · rw [min_eq_left h,min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hh.le])]
    · rw [min_eq_right h,min_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h hh.le])]
  have hmax : 1+h*max b z=max (1+h*b) (1+h*z) := by
    rcases le_total b z with h | h
    · rw [max_eq_right h,max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h hh.le])]
    · rw [max_eq_left h,max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hh.le])]
  rw [hmin,hmax,smul_eq_mul] at hsub
  change h*(∫ t in min b z..max b z, |h*u^2+(1+h*t)^2-1|) = _ at hsub
  rw [←hsub]
  have hEq (t:ℝ) : |h*u^2+(1+h*t)^2-1|=h*|2*t+u^2+h*t^2| := by
    rw [show h*u^2+(1+h*t)^2-1=h*(2*t+u^2+h*t^2) by ring,abs_mul,abs_of_pos hh]
  simp_rw [hEq]
  rw [intervalIntegral.integral_const_mul]
  ring

end OutwardVerticalDefect
#print axioms OutwardVerticalDefect.integral_abs_sub_endpoint
#print axioms OutwardVerticalDefect.scaled_slice_sandwich
#print axioms OutwardVerticalDefect.physical_slice_eq_scaled
