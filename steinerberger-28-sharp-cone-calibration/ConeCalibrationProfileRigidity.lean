import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Algebraic calibration for the candidate optimal local cone perturbation.
    This is only a scalar ingredient, not the geometric sharp-constant theorem. -/

namespace ConeCalibration

noncomputable def b (m : ℝ) : ℝ := (m + 3) / (m + 1)
noncomputable def g (m t : ℝ) : ℝ := (1 - t) * (1 - b m * t)

theorem b_pos {m : ℝ} (hm : 0 < m) : 1 < b m := by
  unfold b
  apply (lt_div_iff₀ (by linarith : 0 < m + 1)).2
  linarith

theorem g_nonneg {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (h : t ≤ 1 / b m) : 0 ≤ g m t := by
  have hb := b_pos hm
  have hbt : b m * t ≤ 1 := by
    have := (le_div_iff₀ (by linarith : 0 < b m)).1 h
    linarith
  have ht1 : t ≤ 1 := by nlinarith
  unfold g
  exact mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hbt)

theorem g_nonpos {m t : ℝ} (hm : 0 < m)
    (h : 1 / b m ≤ t) (ht : t ≤ 1) : g m t ≤ 0 := by
  have hb := b_pos hm
  have hbt : 1 ≤ b m * t := by
    have := (div_le_iff₀ (by linarith : 0 < b m)).1 h
    linarith
  unfold g
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr hbt)

theorem calibration_orthogonality {m : ℝ} (hm : 0 < m) :
    1/(m+1) - (1+b m)/(m+2) + b m/(m+3) = 0 := by
  unfold b
  have h1 : m+1 ≠ 0 := by linarith
  have h2 : m+2 ≠ 0 := by linarith
  have h3 : m+3 ≠ 0 := by linarith
  field_simp
  ring

theorem calibration_square {m : ℝ} (hm : 0 < m) :
    1/m - 2*(1+b m)/(m+1)
      + ((1+b m)^2+2*b m)/(m+2)
      - 2*b m*(1+b m)/(m+3)
      + (b m)^2/(m+4)
    = 8/(m*(m+1)^2*(m+2)*(m+4)) := by
  unfold b
  have h0 : m ≠ 0 := ne_of_gt hm
  have h1 : m+1 ≠ 0 := by linarith
  have h2 : m+2 ≠ 0 := by linarith
  have h3 : m+3 ≠ 0 := by linarith
  have h4 : m+4 ≠ 0 := by linarith
  field_simp
  ring

theorem positive_variance_factor {d M : ℝ} (hd : 2 ≤ d)
    (hM : M^2 ≤ 2*d/(d+2)) :
    0 < 1 - (d+1)*(2*d+1)*M^2/(4*d^2) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d+2 := by linarith
  have hcoef : 0 ≤ (d+1)*(2*d+1) := by positivity
  have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd2).mp hM) hcoef
  have hden : 0 < 4*d^2 := by positivity
  suffices hstrict : (d+1)*(2*d+1)*M^2 < 4*d^2 by
    exact sub_pos.mpr ((div_lt_iff₀ hden).2 (by simpa using hstrict))
  apply (lt_of_mul_lt_mul_right ?_ hd2.le)
  calc
    (d+1)*(2*d+1)*M^2*(d+2) ≤ (d+1)*(2*d+1)*(2*d) := by
      simpa only [mul_assoc] using h
    _ < 4*d^2*(d+2) := by
      nlinarith [mul_pos hd0 (show 0 < d-1 by linarith)]

end ConeCalibration
#print axioms ConeCalibration.g_nonneg
#print axioms ConeCalibration.g_nonpos
#print axioms ConeCalibration.calibration_orthogonality
#print axioms ConeCalibration.calibration_square

#print axioms ConeCalibration.positive_variance_factor


open intervalIntegral
namespace ConeCalibration

private theorem integral_unit_pow (k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, t^k) = 1 / ((k:ℝ)+1) := by
  rw [integral_pow]
  simp

private theorem integral_unit_const_pow (a : ℝ) (k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, a*t^k) = a / ((k:ℝ)+1) := by
  rw [integral_const_mul, integral_unit_pow]
  ring

theorem actual_calibration_orthogonality (k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, g ((k:ℝ)+1) t * t^(k+1)) = 0 := by
  let m : ℝ := (k:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have heq (t:ℝ) : g m t * t^(k+1) =
      t^(k+1) + (-(1+b m))*t^(k+2) + b m*t^(k+3) := by
    unfold g
    simp only [show k+2=(k+1)+1 by omega, show k+3=(k+1)+2 by omega, pow_add, pow_one]
    ring
  change (∫ t : ℝ in (0:ℝ)..1, g m t * t^(k+1)) = 0
  simp_rw [heq]
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_unit_pow, integral_unit_const_pow, integral_unit_const_pow]
  push_cast
  have h := calibration_orthogonality hm
  dsimp [m] at *
  convert h using 1 ; ring

theorem actual_calibration_square (k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, (g ((k:ℝ)+1) t)^2 * t^k) =
      8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) := by
  let m : ℝ := (k:ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  have heq (t:ℝ) : (g m t)^2 * t^k =
      t^k + (-2*(1+b m))*t^(k+1) +
      ((1+b m)^2+2*b m)*t^(k+2) +
      (-2*b m*(1+b m))*t^(k+3) +
      (b m)^2*t^(k+4) := by
    unfold g
    simp only [pow_add, pow_one]
    ring
  change (∫ t : ℝ in (0:ℝ)..1, g m t ^ 2 * t^k) = _
  simp_rw [heq]
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    integral_unit_pow, integral_unit_const_pow, integral_unit_const_pow,
    integral_unit_const_pow, integral_unit_const_pow]
  push_cast
  have h := calibration_square hm
  dsimp [m] at *
  convert h using 1 <;> ring

end ConeCalibration
#print axioms ConeCalibration.actual_calibration_orthogonality
#print axioms ConeCalibration.actual_calibration_square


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


/-! Closed scalar endpoint for continuous concave normalized vertical profiles.
The profile is parametrized on [0,1], not yet linked to convex geometry. -/

open Set MeasureTheory
open scoped Interval

namespace ConeCalibration

/-- Exact sharp weighted quadratic integral lower bound, for integer exponent k=d-2.
The optimizer is the affine profile z(t)=1-(1+b)t with b=(k+4)/(k+2). -/
theorem concave_profile_sharp_bound (k : ℕ) (z : ℝ → ℝ)
    (hz : ConcaveOn ℝ (Icc 0 1) z)
    (hz0 : z 0 = 1) (cz : ContinuousOn z (Icc 0 1)) :
    8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) ≤
      ∫ t : ℝ in (0:ℝ)..1, (z t + b ((k:ℝ)+1)*t^2)^2*t^k := by
  let m := (k:ℝ)+1
  let q : ℝ → ℝ := fun t => 1-(1+b m)*t
  let f : ℝ → ℝ := fun t => z t - q t
  let c : ℝ := 1 / b m
  have hm : 0 < m := by dsimp [m]; positivity
  have hb := b_pos hm
  have hb0 : 0 < b m := by linarith
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcle : c ≤ 1 := by
    dsimp [c]
    exact (div_le_one hb0).2 hb.le
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨hcpos.le, hcle⟩
  have cq : ContinuousOn q (Icc 0 1) := by dsimp [q]; fun_prop
  have hf : ConcaveOn ℝ (Icc 0 1) f := by
    have hq : ConvexOn ℝ (Icc 0 1) q := by
      refine ⟨hz.1, ?_⟩
      intro x hx y hy a' b' ha hb hab
      dsimp [q]
      have hlin : a' * (1-(1+b m)*x) + b'*(1-(1+b m)*y) =
          (a'+b')-(1+b m)*(a'*x+b'*y) := by ring
      rw [hlin, hab]
    exact hz.sub hq
  have hf0 : f 0 = 0 := by simp [f,q,hz0]
  have cf : ContinuousOn f (Icc 0 1) := cz.sub cq
  have cg : ContinuousOn (g m) (Icc 0 1) := by unfold g; fun_prop
  have cw : ContinuousOn (fun t : ℝ => t^k) (Icc 0 1) := continuousOn_id.pow k
  have hg₁ : ∀ t ∈ Icc (0:ℝ) 1, t ≤ c → 0 ≤ g m t := by
    intro t ht htc
    exact g_nonneg hm ht.1 htc
  have hg₂ : ∀ t ∈ Icc (0:ℝ) 1, c ≤ t → g m t ≤ 0 := by
    intro t ht hct
    exact g_nonpos hm hct ht.2
  have hw : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ t^k := by
    intro t ht
    exact pow_nonneg ht.1 k
  have hOrth : (∫ t : ℝ in (0:ℝ)..1, (g m t * t)*t^k) = 0 := by
    have heq (t:ℝ) : (g m t * t)*t^k = g m t*t^(k+1) := by rw [pow_succ]; ring
    simp_rw [heq]
    exact actual_calibration_orthogonality k
  have h := ConeCalibrationIntegral.weighted_square_comparison hf hf0 hc hcpos
    hg₁ hg₂ hw cf cg cw hOrth
  rw [show (∫ x : ℝ in (0:ℝ)..1, (g m x)^2*x^k) =
      8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) from
        actual_calibration_square k] at h
  have heq (t:ℝ) : (g m t + f t)^2*t^k = (z t+b m*t^2)^2*t^k := by
    have hh : g m t + f t = z t+b m*t^2 := by
      dsimp [f,q,g]
      ring
    rw [hh]
  simp_rw [heq] at h
  exact h

/-- The candidate affine profile is admissible and attains the lower bound. -/
theorem concave_profile_attainment (k : ℕ) :
    let z : ℝ → ℝ := fun t => 1 - (1+b ((k:ℝ)+1))*t
    ConcaveOn ℝ (Icc 0 1) z ∧ z 0 = 1 ∧ ContinuousOn z (Icc 0 1) ∧
      (∫ t : ℝ in (0:ℝ)..1, (z t + b ((k:ℝ)+1)*t^2)^2*t^k) =
      8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) := by
  dsimp
  refine ⟨⟨convex_Icc _ _, ?_⟩, by simp, by fun_prop, ?_⟩
  · intro x hx y hy a' b' ha hb hab
    simp only [smul_eq_mul]
    have hlin : a' * (1-(1+b ((k:ℝ)+1))*x) + b'*(1-(1+b ((k:ℝ)+1))*y) =
          (a'+b')-(1+b ((k:ℝ)+1))*(a'*x+b'*y) := by ring
    rw [hlin, hab]
  · have heq (t:ℝ) : (1 - (1+b ((k:ℝ)+1))*t + b ((k:ℝ)+1)*t^2)^2*t^k =
        (g ((k:ℝ)+1) t)^2*t^k := by unfold g; ring
    simp_rw [heq]
    exact actual_calibration_square k

end ConeCalibration

#print axioms ConeCalibration.concave_profile_sharp_bound
#print axioms ConeCalibration.concave_profile_attainment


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

namespace ConeCalibration
open Set MeasureTheory
open scoped Interval

/-- The actual normalized energy controls the deviation from the affine
minimizer, not only the sharp scalar value. -/
theorem concave_profile_residual_bound (k : ℕ) (z : ℝ → ℝ)
    (hz : ConcaveOn ℝ (Icc 0 1) z) (hz0 : z 0 = 1)
    (cz : ContinuousOn z (Icc 0 1)) :
    8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) +
      (∫ t : ℝ in (0:ℝ)..1, (z t - (1-(1+b ((k:ℝ)+1))*t))^2*t^k) ≤
      ∫ t : ℝ in (0:ℝ)..1, (z t + b ((k:ℝ)+1)*t^2)^2*t^k := by
  let m := (k:ℝ)+1
  let q : ℝ → ℝ := fun t => 1-(1+b m)*t
  let f : ℝ → ℝ := fun t => z t - q t
  let c : ℝ := 1 / b m
  have hm : 0 < m := by dsimp [m]; positivity
  have hb := b_pos hm
  have hb0 : 0 < b m := by linarith
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcle : c ≤ 1 := by
    dsimp [c]
    exact (div_le_one hb0).2 hb.le
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨hcpos.le, hcle⟩
  have cq : ContinuousOn q (Icc 0 1) := by dsimp [q]; fun_prop
  have hf : ConcaveOn ℝ (Icc 0 1) f := by
    have hq : ConvexOn ℝ (Icc 0 1) q := by
      refine ⟨hz.1, ?_⟩
      intro x hx y hy a' b' ha hb hab
      dsimp [q]
      have hlin : a' * (1-(1+b m)*x) + b'*(1-(1+b m)*y) =
          (a'+b')-(1+b m)*(a'*x+b'*y) := by ring
      rw [hlin, hab]
    exact hz.sub hq
  have hf0 : f 0 = 0 := by simp [f,q,hz0]
  have cf : ContinuousOn f (Icc 0 1) := cz.sub cq
  have cg : ContinuousOn (g m) (Icc 0 1) := by unfold g; fun_prop
  have cw : ContinuousOn (fun t : ℝ => t^k) (Icc 0 1) := continuousOn_id.pow k
  have hg₁ : ∀ t ∈ Icc (0:ℝ) 1, t ≤ c → 0 ≤ g m t := by
    intro t ht htc
    exact g_nonneg hm ht.1 htc
  have hg₂ : ∀ t ∈ Icc (0:ℝ) 1, c ≤ t → g m t ≤ 0 := by
    intro t ht hct
    exact g_nonpos hm hct ht.2
  have hw : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ t^k := by
    intro t ht
    exact pow_nonneg ht.1 k
  have hOrth : (∫ t : ℝ in (0:ℝ)..1, (g m t * t)*t^k) = 0 := by
    have heq (t:ℝ) : (g m t * t)*t^k = g m t*t^(k+1) := by rw [pow_succ]; ring
    simp_rw [heq]
    exact actual_calibration_orthogonality k
  have h := ConeCalibrationIntegral.weighted_square_remainder hf hf0 hc hcpos
    hg₁ hg₂ hw cf cg cw hOrth
  rw [show (∫ x : ℝ in (0:ℝ)..1, (g m x)^2*x^k) =
      8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)) from
        actual_calibration_square k] at h
  have heq (t:ℝ) : (g m t + f t)^2*t^k = (z t+b m*t^2)^2*t^k := by
    have hh : g m t + f t = z t+b m*t^2 := by dsimp [f,q,g]; ring
    rw [hh]
  simp_rw [heq] at h
  exact h

/-- Equality in the scalar calibration fixes the entire continuous profile
on the closed interval. -/
theorem concave_profile_unique (k : ℕ) (z : ℝ → ℝ)
    (hz : ConcaveOn ℝ (Icc 0 1) z) (hz0 : z 0 = 1)
    (cz : ContinuousOn z (Icc 0 1))
    (he : (∫ t : ℝ in (0:ℝ)..1, (z t + b ((k:ℝ)+1)*t^2)^2*t^k) =
     8 / (((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5))) :
    ∀ t ∈ Icc (0:ℝ) 1, z t = 1-(1+b ((k:ℝ)+1))*t := by
  let v : ℝ → ℝ := fun t => (z t - (1-(1+b ((k:ℝ)+1))*t))^2*t^k
  have hrest := concave_profile_residual_bound k z hz hz0 cz
  rw [he] at hrest
  have hv : (∫ t in (0:ℝ)..1, v t) ≤ 0 := by dsimp [v]; linarith
  have cv : ContinuousOn v (Icc 0 1) := by
    dsimp [v]
    fun_prop
  intro t ht
  by_cases ht0 : t=0
  · simpa [ht0] using hz0
  by_contra hne
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hvpos : 0 < v t := by
    dsimp [v]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (pow_pos htpos k)
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0:ℝ)<1 by norm_num) (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1)) cv
    (show ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ v x from by
      intro x hx
      dsimp [v]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg hx.1.le k))
    ⟨t,ht,hvpos⟩
  simp at hlt
  linarith

end ConeCalibration

#print axioms ConeCalibration.concave_profile_residual_bound
#print axioms ConeCalibration.concave_profile_unique
