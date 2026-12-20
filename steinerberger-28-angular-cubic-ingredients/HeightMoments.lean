import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Interval

namespace SphereEvenMoment

def weight (n : ℕ) (t : ℝ) : ℝ := (1-t^2)^((n:ℝ)/2-1)

def weighted (n k : ℕ) : ℝ :=
  ∫ t in (-1:ℝ)..1, weight n t * t^k

theorem weight_cont {n : ℕ} (hn : 2 ≤ n) : Continuous (weight n) := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.continuous_rpow_const (show 0 ≤ (n:ℝ)/2-1 by linarith)).comp (by fun_prop)

theorem weighted_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((k:ℝ)+1+n) * weighted n (k+2) = ((k:ℝ)+1) * weighted n k := by
  let F := fun t : ℝ => t^(k+1)*(1-t^2)^((n:ℝ)/2)
  have hF : Continuous F :=
    (by fun_prop : Continuous (fun t : ℝ => t^(k+1))).mul
      ((Real.continuous_rpow_const (show 0 ≤ (n:ℝ)/2 by positivity)).comp (by fun_prop))
  have hD (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt F (((k:ℝ)+1)*(weight n t*t^k) -
        ((k:ℝ)+1+n)*(weight n t*t^(k+2))) t := by
    have hm : 0 < 1-t := by linarith [ht.2]
    have hp : 0 < 1+t := by linarith [ht.1]
    have hw : 0 < 1-t^2 := by nlinarith [mul_pos hm hp]
    have dw : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      apply ((hasDerivAt_const t (1 : ℝ)).sub h2).congr_deriv
      ring
    have hh := ((hasDerivAt_id t).pow (k+1)).mul (dw.rpow_const
      (p := (n:ℝ)/2) (Or.inl hw.ne'))
    apply hh.congr_deriv
    simp only [weight,Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
    have hs : (1-t^2)^((n:ℝ)/2) = (1-t^2)^((n:ℝ)/2-1)*(1-t^2) := by
      calc
        _ = (1-t^2)^((n:ℝ)/2-1+1) := by
          congr 1
          ring
        _ = _ := by rw [Real.rpow_add hw, Real.rpow_one]
    rw [pow_succ t k, hs, pow_add t k 2]
    ring
  have hI (i : ℕ) (c : ℝ) :
      IntervalIntegrable (fun t : ℝ => c*(weight n t*t^i)) volume (-1) 1 :=
    (((weight_cont hn).mul (by fun_prop)).const_mul c).intervalIntegrable (-1) 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    hF.continuousOn (fun t ht => hD t ht) ((hI k _).sub (hI (k+2) _))
  rw [intervalIntegral.integral_sub (hI k _) (hI (k+2) _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hz : (n:ℝ)/2 ≠ 0 := by positivity
  norm_num [F,Real.zero_rpow hz] at h
  exact (sub_eq_zero.mp h).symm

theorem normalized_two_four_six {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c * weighted n 0 = 1) :
    c * weighted n 2 = 1/(n+1:ℝ) ∧
    c * weighted n 4 = 3/((n+1:ℝ)*(n+3)) ∧
    c * weighted n 6 = 15/((n+1:ℝ)*(n+3)*(n+5)) := by
  have h2₀ := weighted_recurrence hn 0
  have h4₀ := weighted_recurrence hn 2
  have h6₀ := weighted_recurrence hn 4
  norm_num at h2₀ h4₀ h6₀
  have h2 := congrArg (fun z => c*z) h2₀
  have h4 := congrArg (fun z => c*z) h4₀
  have h6 := congrArg (fun z => c*z) h6₀
  have h2' : c * weighted n 2 = 1/(n+1:ℝ) := by
    apply (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).2
    calc
      _ = c * weighted n 0 := by nlinarith only [h2]
      _ = 1 := hc
  have h4' : c * weighted n 4 = 3/((n+1:ℝ)*(n+3)) := by
    apply (eq_div_iff (by positivity : (n+1:ℝ)*(n+3) ≠ 0)).2
    have H : (c*weighted n 4)*(n+3:ℝ) = 3/(n+1:ℝ) := by
      rw [show (3:ℝ)/(n+1) = 3*(1/(n+1)) by ring, ← h2']
      nlinarith only [h4]
    calc
      _ = (c*weighted n 4)*(n+3:ℝ)*(n+1) := by ring
      _ = 3 := by rw [H]; field_simp
  refine ⟨h2',h4',?_⟩
  apply (eq_div_iff (by positivity : (n+1:ℝ)*(n+3)*(n+5) ≠ 0)).2
  have H : (c*weighted n 6)*(n+5:ℝ) = 15/((n+1:ℝ)*(n+3)) := by
    rw [show (15:ℝ)/((n+1:ℝ)*(n+3)) = 5*(3/((n+1:ℝ)*(n+3))) by ring, ← h4']
    nlinarith only [h6]
  calc
    _ = (c*weighted n 6)*(n+5:ℝ)*((n+1)*(n+3)) := by ring
    _ = 15 := by rw [H]; field_simp

#print axioms weighted_recurrence
#print axioms normalized_two_four_six
end SphereEvenMoment
/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open MeasureTheory
namespace SphereEvenMoment

theorem normalized_eight {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c * weighted n 0 = 1) :
    c * weighted n 8 = 105/((n+1:ℝ)*(n+3)*(n+5)*(n+7)) := by
  have h := weighted_recurrence hn 6
  norm_num at h
  have h' := congrArg (fun z : ℝ => c * z) h
  have h6 := (normalized_two_four_six hn hc).2.2
  have he : (c * weighted n 8)*(n+7:ℝ) = 105/((n+1:ℝ)*(n+3)*(n+5)) := by
    rw [show (105:ℝ)/((n+1)*(n+3)*(n+5)) =
       7*(15/((n+1)*(n+3)*(n+5))) by ring, ← h6]
    nlinarith only [h']
  apply (eq_div_iff (by positivity : (n+1:ℝ)*(n+3)*(n+5)*(n+7) ≠ 0)).2
  calc
    _ = ((c * weighted n 8)*(n+7:ℝ))*((n+1:ℝ)*(n+3)*(n+5)) := by ring
    _ = 105 := by rw [he]; field_simp

#print axioms normalized_eight
end SphereEvenMoment
