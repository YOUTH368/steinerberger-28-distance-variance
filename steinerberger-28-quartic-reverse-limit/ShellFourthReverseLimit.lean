/- SPDX-License-Identifier: MIT -/
import ShellFourthOptimumLimitScalar
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace ShellVarianceFourth

/-- The reciprocal-dimensional limit is equivalent to an eventual
fourth-order remainder estimate with any prescribed positive coefficient.
Useful for transferring the optimum asymptotic to all volume scales. -/
theorem dimension_fourth_limit_remainder (F P : ℕ→ℝ) (C : ℝ)
    (hlim : Tendsto (fun n : ℕ=>((n:ℝ)+1)^4*(F n-P n)) atTop (𝓝 C))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, |F n-(P n+(1/((n:ℝ)+1))^4*C)|≤ε*(1/((n:ℝ)+1))^4 := by
  filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn
  have hn' : |((n:ℝ)+1)^4*(F n-P n)-C|≤ε := by
    simpa only [Real.dist_eq] using hn.le
  have hp : 0<((n:ℝ)+1)^4 := by positivity
  have ht : ((n:ℝ)+1)^4*(F n-(P n+(1/((n:ℝ)+1))^4*C))=
      ((n:ℝ)+1)^4*(F n-P n)-C := by
    field_simp [show ((n:ℝ)+1)≠0 by positivity]
    ring
  rw [←ht,abs_mul,abs_of_pos hp] at hn'
  have h := (le_div_iff₀ hp).mpr (show
      |F n-(P n+(1/((n:ℝ)+1))^4*C)| * ((n:ℝ)+1)^4≤ε by
    simpa only [mul_comm] using hn')
  simpa only [div_eq_mul_inv,one_div,one_mul,inv_pow] using h

#print axioms dimension_fourth_limit_remainder
end ShellVarianceFourth
