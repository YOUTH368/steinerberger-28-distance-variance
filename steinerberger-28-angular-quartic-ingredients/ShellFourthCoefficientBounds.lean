/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
set_option warningAsError true
noncomputable section
namespace ShellVarianceFourth

theorem fourth_coefficient_bounds {j k m l : ℝ}
    (hj : 0≤j ∧ j≤1) (hk : 0≤k ∧ k≤2) (hm : 0≤m ∧ m≤6) (hl : 0≤l ∧ l≤24) :
    |mean1 j|≤100 ∧ |mean2 j k|≤100 ∧ |mean3 j k m|≤100 ∧ |mean4 j k m l|≤100 ∧
    |variance2 j k|≤100 ∧ |variance3 j k m|≤100 ∧ |variance4 j k m l|≤100 := by
  have hj2 : j^2≤1 := by simpa using pow_le_pow_left₀ hj.1 hj.2 2
  have hj3 : j^3≤1 := by simpa using pow_le_pow_left₀ hj.1 hj.2 3
  have hj4 : j^4≤1 := by simpa using pow_le_pow_left₀ hj.1 hj.2 4
  have hk2 : k^2≤4 := by nlinarith only [pow_le_pow_left₀ hk.1 hk.2 2]
  have hjk : j*k≤2 := by nlinarith only [mul_le_mul hj.2 hk.2 hk.1 (by norm_num : (0:ℝ)≤1)]
  have hjm : j*m≤6 := by nlinarith only [mul_le_mul hj.2 hm.2 hm.1 (by norm_num : (0:ℝ)≤1)]
  have hj2k : j^2*k≤2 := by nlinarith only [mul_le_mul hj2 hk.2 hk.1 (by norm_num : (0:ℝ)≤1)]
  unfold mean1 mean2 mean3 mean4 variance2 variance3 variance4
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith only [hj.1,hj.2,hk.1,hk.2,hm.1,hm.2,hl.1,hl.2,sq_nonneg j,pow_nonneg hj.1 3,
      pow_nonneg hj.1 4,sq_nonneg k,hj2,hj3,hj4,hk2,hjk,hjm,hj2k,
      mul_nonneg hj.1 hk.1,mul_nonneg hj.1 hm.1,mul_nonneg (sq_nonneg j) hk.1]

#print axioms fourth_coefficient_bounds
end ShellVarianceFourth
