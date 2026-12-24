import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Scalar weighted concave calibration. Strictly an analytic ingredient of the
sharp local Hausdorff coefficient proof, not a formalization of the geometric theorem. -/

open Set MeasureTheory
open scoped Interval

namespace ConeCalibrationIntegral

/-- The chord through the origin and `c` lies below a concave function before c,
and above the function after c. -/
theorem chord_left {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (h0 : f 0 = 0) {c t : ℝ} (hc : c ∈ Icc 0 1) (hcpos : 0 < c)
    (ht : t ∈ Icc 0 1) (htc : t ≤ c) :
    (f c / c) * t ≤ f t := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hv : 0 ≤ t / c := div_nonneg ht.1 hcpos.le
  have hv' : t / c ≤ 1 := (div_le_one hcpos).2 htc
  have h := hf.2 h₀ hc (sub_nonneg.mpr hv') hv
    (show 1 - t / c + t / c = 1 by ring)
  have eq : (1 - t / c) * 0 + (t / c) * c = t := by
    rw [mul_zero, zero_add, div_mul_cancel₀ _ hcpos.ne']
  simp only [smul_eq_mul, h0, mul_zero, zero_add] at h
  have he : (t / c) * c = t := div_mul_cancel₀ _ hcpos.ne'
  rw [he] at h
  calc
    f c / c * t = t / c * f c := by ring
    _ ≤ f t := h

theorem chord_right {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f)
    (h0 : f 0 = 0) {c t : ℝ} (hc : c ∈ Icc 0 1) (hcpos : 0 < c)
    (ht : t ∈ Icc 0 1) (hct : c ≤ t) :
    f t ≤ (f c / c) * t := by
  have htpos : 0 < t := lt_of_lt_of_le hcpos hct
  have haux := chord_left hf h0 ht htpos hc hct
  have haux' : f t * c ≤ f c * t := by
    have h := mul_le_mul_of_nonneg_right haux htpos.le
    calc
      f t * c = (f t / t * c) * t := by field_simp
      _ ≤ f c * t := h
  have haux'' := (le_div_iff₀ hcpos).2 haux'
  calc
    f t ≤ f c * t / c := haux''
    _ = f c / c * t := by ring

/-- Pointwise nonnegativity of the calibrated cross term. -/
theorem cross_nonneg {f g : ℝ → ℝ} {c t : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : f 0 = 0)
    (hc : c ∈ Icc 0 1) (hcpos : 0 < c)
    (ht : t ∈ Icc 0 1)
    (hg₁ : ∀ x ∈ Icc 0 1, x ≤ c → 0 ≤ g x)
    (hg₂ : ∀ x ∈ Icc 0 1, c ≤ x → g x ≤ 0) :
    0 ≤ g t * (f t - f c / c * t) := by
  rcases le_total t c with h | h
  · exact mul_nonneg (hg₁ t ht h)
      (sub_nonneg.mpr (chord_left hf h0 hc hcpos ht h))
  · exact mul_nonneg_of_nonpos_of_nonpos (hg₂ t ht h)
      (sub_nonpos.mpr (chord_right hf h0 hc hcpos ht h))

/-- Weighted integral square comparison under one exact orthogonality moment.
This includes the intended weight `x^n` (n=d-2) and calibration polynomial. -/
theorem weighted_square_comparison {f g w : ℝ → ℝ} {c : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : f 0 = 0)
    (hc : c ∈ Icc 0 1) (hcpos : 0 < c)
    (hg₁ : ∀ x ∈ Icc 0 1, x ≤ c → 0 ≤ g x)
    (hg₂ : ∀ x ∈ Icc 0 1, c ≤ x → g x ≤ 0)
    (hw : ∀ x ∈ Icc 0 1, 0 ≤ w x)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (cw : ContinuousOn w (Icc 0 1))
    (hOrth : (∫ x in (0:ℝ)..1, (g x * x) * w x) = 0) :
    (∫ x in (0:ℝ)..1, (g x)^2 * w x) ≤
      (∫ x in (0:ℝ)..1, (g x + f x)^2 * w x) := by
  let k := f c / c
  let a := fun x : ℝ => (g x)^2 * w x
  let b := fun x : ℝ => (g x * x) * w x
  let z := fun x : ℝ => (g x + f x)^2 * w x
  have ca : ContinuousOn a (Icc 0 1) := (cg.pow 2).mul cw
  have cb : ContinuousOn b (Icc 0 1) := (cg.mul continuousOn_id).mul cw
  have cz : ContinuousOn z (Icc 0 1) := ((cg.add cf).pow 2).mul cw
  have cab : ContinuousOn (fun x => a x + (2*k) * b x) (Icc 0 1) :=
    ca.add (continuousOn_const.mul cb)
  have ai : IntervalIntegrable a volume 0 1 :=
    ca.intervalIntegrable_of_Icc (by norm_num)
  have bi : IntervalIntegrable b volume 0 1 :=
    cb.intervalIntegrable_of_Icc (by norm_num)
  have zi : IntervalIntegrable z volume 0 1 :=
    cz.intervalIntegrable_of_Icc (by norm_num)
  have abi : IntervalIntegrable (fun x => a x + (2*k) * b x) volume 0 1 := cab.intervalIntegrable_of_Icc (show (0:ℝ) ≤ 1 by norm_num)
  have hcmp := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) abi zi
    (show ∀ x ∈ Icc 0 1, a x + (2*k) * b x ≤ z x from by
      intro x hx
      have hcross : 0 ≤ g x * (f x - k * x) :=
        cross_nonneg hf h0 hc hcpos hx hg₁ hg₂
      have hsum : 0 ≤ 2 * (g x * (f x - k*x)) + (f x)^2 := by positivity
      have hm := mul_nonneg hsum (hw x hx)
      dsimp [a, b, z]
      nlinarith only [hm])
  have hsplit : (∫ x in (0:ℝ)..1, a x + (2*k) * b x) =
      (∫ x in (0:ℝ)..1, a x) + (2*k) * (∫ x in (0:ℝ)..1, b x) := by
    rw [intervalIntegral.integral_add ai (bi.const_mul (2*k))]
    rw [intervalIntegral.integral_const_mul]
  rw [hsplit] at hcmp
  have hbzero : (∫ x in (0:ℝ)..1, b x) = 0 := hOrth
  rw [hbzero, mul_zero, add_zero] at hcmp
  exact hcmp

end ConeCalibrationIntegral

#print axioms ConeCalibrationIntegral.chord_left
#print axioms ConeCalibrationIntegral.chord_right
#print axioms ConeCalibrationIntegral.cross_nonneg
#print axioms ConeCalibrationIntegral.weighted_square_comparison

open Set MeasureTheory
open scoped Interval

namespace ConeCalibrationIntegral

/-- A quantitative remainder: deviation of the profile from the calibrated
affine profile is bounded by the full weighted quadratic energy excess. -/
theorem weighted_square_remainder {f g w : ℝ → ℝ} {c : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (h0 : f 0 = 0)
    (hc : c ∈ Icc 0 1) (hcpos : 0 < c)
    (hg₁ : ∀ x ∈ Icc 0 1, x ≤ c → 0 ≤ g x)
    (hg₂ : ∀ x ∈ Icc 0 1, c ≤ x → g x ≤ 0)
    (hw : ∀ x ∈ Icc 0 1, 0 ≤ w x)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (cw : ContinuousOn w (Icc 0 1))
    (hOrth : (∫ x in (0:ℝ)..1, (g x * x) * w x) = 0) :
    (∫ x in (0:ℝ)..1, (g x)^2 * w x) +
      (∫ x in (0:ℝ)..1, (f x)^2 * w x) ≤
      (∫ x in (0:ℝ)..1, (g x + f x)^2 * w x) := by
  let k := f c / c
  let a := fun x : ℝ => (g x)^2 * w x
  let b := fun x : ℝ => (g x * x) * w x
  let v := fun x : ℝ => (f x)^2 * w x
  let z := fun x : ℝ => (g x + f x)^2 * w x
  have ca : ContinuousOn a (Icc 0 1) := (cg.pow 2).mul cw
  have cv : ContinuousOn v (Icc 0 1) := (cf.pow 2).mul cw
  have cb : ContinuousOn b (Icc 0 1) := (cg.mul continuousOn_id).mul cw
  have cz : ContinuousOn z (Icc 0 1) := ((cg.add cf).pow 2).mul cw
  have cab : ContinuousOn (fun x => (a x + v x) + (2*k) * b x) (Icc 0 1) :=
    (ca.add cv).add (continuousOn_const.mul cb)
  have ai : IntervalIntegrable a volume 0 1 :=
    ca.intervalIntegrable_of_Icc (by norm_num)
  have vi : IntervalIntegrable v volume 0 1 :=
    cv.intervalIntegrable_of_Icc (by norm_num)
  have bi : IntervalIntegrable b volume 0 1 :=
    cb.intervalIntegrable_of_Icc (by norm_num)
  have zi : IntervalIntegrable z volume 0 1 :=
    cz.intervalIntegrable_of_Icc (by norm_num)
  have abi : IntervalIntegrable (fun x => (a x+v x) + (2*k) * b x) volume 0 1 :=
    cab.intervalIntegrable_of_Icc (show (0:ℝ) ≤ 1 by norm_num)
  have hcmp := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num) abi zi
    (show ∀ x ∈ Icc 0 1, (a x+v x) + (2*k) * b x ≤ z x from by
      intro x hx
      have hcross : 0 ≤ g x * (f x - k * x) :=
        cross_nonneg hf h0 hc hcpos hx hg₁ hg₂
      have hm := mul_nonneg (show 0 ≤ 2 * (g x * (f x-k*x)) by positivity) (hw x hx)
      dsimp [a, b, v, z]
      nlinarith only [hm])
  have hsplit : (∫ x in (0:ℝ)..1, (a x+v x) + (2*k) * b x) =
      (∫ x in (0:ℝ)..1, a x) + (∫ x in (0:ℝ)..1, v x) +
       (2*k) * (∫ x in (0:ℝ)..1, b x) := by
    rw [intervalIntegral.integral_add (ai.add vi) (bi.const_mul (2*k))]
    rw [intervalIntegral.integral_add ai vi, intervalIntegral.integral_const_mul]
  rw [hsplit] at hcmp
  have hbzero : (∫ x in (0:ℝ)..1, b x) = 0 := hOrth
  rw [hbzero, mul_zero, add_zero] at hcmp
  exact hcmp

end ConeCalibrationIntegral

#print axioms ConeCalibrationIntegral.weighted_square_remainder
