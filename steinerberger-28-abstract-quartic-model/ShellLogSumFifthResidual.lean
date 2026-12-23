/- SPDX-License-Identifier: MIT -/
import ShellLogSumMomentsGeneric
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace ShellVarianceFourth

/-- Pure fifth log-sum moment bound via the independent factorial moments. -/
theorem fifth_log_sum_moment_bound_generic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ→ℝ) (hL : ∀ᵐ x ∂μ, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) μ)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂μ)≤(k.factorial:ℝ)) :
    Integrable (fun p : ℝ×ℝ=>(1+L p.1+L p.2)^5) (μ.prod μ) ∧
    (∫ p : ℝ×ℝ,(1+L p.1+L p.2)^5 ∂μ.prod μ)≤1631 := by
  have h := one_plus_log_sum_moment_bound_generic μ L hL hI hJ 5
  norm_num [Finset.sum_range_succ,Nat.factorial,Nat.choose] at h
  exact h

/-- A fifth-order log envelope gives the uniform factorial-moment
expectation constant 1631, assuming an arbitrary pointwise error bound. -/
theorem generic_fifth_residual_bound_factorial
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ → ℝ) (hL : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hI : ∀ k : ℕ, Integrable (fun x => L x^k) μ)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂μ) ≤ (k.factorial:ℝ))
    (F T : ℝ×ℝ → ℝ) (hF : Integrable F (μ.prod μ)) (hT : Integrable T (μ.prod μ))
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hPt : ∀ᵐ p ∂μ.prod μ, |F p-T p| ≤ K*(1+L p.1+L p.2)^5*t^5) :
    |(∫ p,F p ∂μ.prod μ)-(∫ p,T p ∂μ.prod μ)| ≤ K*1631*t^5 := by
  obtain ⟨hI5,hJ5⟩ := fifth_log_sum_moment_bound_generic μ L hL hI hJ
  let E (p : ℝ×ℝ) := (K*t^5)*(1+L p.1+L p.2)^5
  have hE : Integrable E (μ.prod μ) := hI5.const_mul _
  have hPt' : ∀ᵐ p ∂μ.prod μ, ‖F p-T p‖ ≤ E p := by
    filter_upwards [hPt] with p hp
    rw [Real.norm_eq_abs]
    exact hp.trans_eq (by unfold E; ring)
  have h := norm_integral_le_of_norm_le hE hPt'
  rw [integral_sub hF hT,Real.norm_eq_abs] at h
  have he : (∫ p,E p ∂μ.prod μ) =
      (K*t^5)*(∫ p : ℝ×ℝ,(1+L p.1+L p.2)^5 ∂μ.prod μ) := by
    unfold E
    rw [integral_const_mul]
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hJ5 (by positivity : 0≤K*t^5)).trans_eq (by ring))

#print axioms fifth_log_sum_moment_bound_generic
#print axioms generic_fifth_residual_bound_factorial
end ShellVarianceFourth
