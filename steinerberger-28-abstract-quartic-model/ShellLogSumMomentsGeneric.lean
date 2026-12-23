/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace ShellVarianceFourth

/-- An independent product of two nonnegative random variables whose moments
are bounded by k! has the sum moments bounded by (k+1)!. -/
theorem log_sum_moment_bound_generic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ→ℝ) (hL : ∀ᵐ x ∂μ, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) μ)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂μ)≤(k.factorial:ℝ)) (m : ℕ) :
    Integrable (fun p : ℝ×ℝ=>(L p.1+L p.2)^m) (μ.prod μ) ∧
    (∫ p : ℝ×ℝ,(L p.1+L p.2)^m ∂μ.prod μ)≤((m+1).factorial:ℝ) := by
  let j (k : ℕ) := ∫ x,L x^k ∂μ
  have hj0 (k : ℕ) : 0≤j k := integral_nonneg_of_ae (hL.mono fun x hx=>pow_nonneg hx _)
  let f (k : ℕ) (p : ℝ×ℝ) := L p.1^k*L p.2^(m-k)*(m.choose k:ℝ)
  have hf (k : ℕ) : Integrable (f k) (μ.prod μ) := by
    have h := (hI k).smul_prod (hI (m-k))
    simpa only [f,smul_eq_mul,mul_comm] using h.const_mul (m.choose k:ℝ)
  have hfun : (fun p : ℝ×ℝ=>(L p.1+L p.2)^m) =
      ∑ k ∈ Finset.range (m+1), f k := by
    funext p
    simpa only [Finset.sum_apply,f] using add_pow (L p.1) (L p.2) m
  rw [hfun]
  refine ⟨integrable_finsetSum' _ (fun k _=>hf k),?_⟩
  change (∫ p,(∑ k ∈ Finset.range (m+1), f k) p ∂μ.prod μ)≤_
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun k _=>hf k)]
  have hfJ (k : ℕ) : (∫ p,f k p ∂μ.prod μ)=j k*j (m-k)*(m.choose k:ℝ) := by
    unfold f
    rw [integral_mul_const]
    have hp : (∫ a : ℝ×ℝ,L a.1^k*L a.2^(m-k) ∂μ.prod μ) = j k*j (m-k) := by
      exact integral_prod_mul (μ:=μ) (ν:=μ) (fun x=>L x^k) (fun x=>L x^(m-k))
    rw [hp]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (m.factorial:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [hfJ]
      have hkm : k≤m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hmul := mul_le_mul (hJ k) (hJ (m-k)) (hj0 (m-k)) (by positivity : 0≤(k.factorial:ℝ))
      have hmul' := mul_le_mul_of_nonneg_right hmul (show 0≤(m.choose k:ℝ) by positivity)
      have he : (k.factorial:ℝ)*((m-k).factorial:ℝ)*(m.choose k:ℝ)=(m.factorial:ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hkm
        have hreal : (m.choose k:ℝ)*(k.factorial:ℝ)*((m-k).factorial:ℝ)=(m.factorial:ℝ) := by
          exact_mod_cast hnat
        calc
          _ = (m.choose k:ℝ)*(k.factorial:ℝ)*((m-k).factorial:ℝ) := by ring
          _ = _ := hreal
      exact hmul'.trans_eq he
    _ = ((m+1).factorial:ℝ) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

/-- The m-th moment of one plus the same independent sum is bounded by
the explicit gamma(2,1) comparison coefficient. -/
theorem one_plus_log_sum_moment_bound_generic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ→ℝ) (hL : ∀ᵐ x ∂μ, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) μ)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂μ)≤(k.factorial:ℝ)) (m : ℕ) :
    Integrable (fun p : ℝ×ℝ=>(1+L p.1+L p.2)^m) (μ.prod μ) ∧
    (∫ p : ℝ×ℝ,(1+L p.1+L p.2)^m ∂μ.prod μ)≤
      ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*((k+1).factorial:ℝ) := by
  let S (p : ℝ×ℝ) := L p.1+L p.2
  let f (k : ℕ) (p : ℝ×ℝ) := (m.choose k:ℝ)*S p^k
  have hf (k : ℕ) : Integrable (f k) (μ.prod μ) :=
    (log_sum_moment_bound_generic μ L hL hI hJ k).1.const_mul _
  have hfun : (fun p : ℝ×ℝ=>(1+L p.1+L p.2)^m) =
      ∑ k ∈ Finset.range (m+1), f k := by
    funext p
    rw [show 1+L p.1+L p.2=S p+1 by dsimp [S]; ring,add_pow,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k hk
    simp [f,mul_comm]
  rw [hfun]
  refine ⟨integrable_finsetSum' _ (fun k _=>hf k),?_⟩
  change (∫ p,(∑ k ∈ Finset.range (m+1), f k) p ∂μ.prod μ)≤_
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun k _=>hf k)]
  apply Finset.sum_le_sum
  intro k hk
  unfold f
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (log_sum_moment_bound_generic μ L hL hI hJ k).2 (by positivity)

theorem seventh_log_sum_moment_bound_generic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ→ℝ) (hL : ∀ᵐ x ∂μ, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) μ)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂μ)≤(k.factorial:ℝ)) :
    Integrable (fun p : ℝ×ℝ=>(1+L p.1+L p.2)^7) (μ.prod μ) ∧
    (∫ p : ℝ×ℝ,(1+L p.1+L p.2)^7 ∂μ.prod μ)≤95901 := by
  have h := one_plus_log_sum_moment_bound_generic μ L hL hI hJ 7
  norm_num [Finset.sum_range_succ,Nat.factorial,Nat.choose] at h
  exact h

#print axioms log_sum_moment_bound_generic
#print axioms one_plus_log_sum_moment_bound_generic
#print axioms seventh_log_sum_moment_bound_generic
end ShellVarianceFourth
