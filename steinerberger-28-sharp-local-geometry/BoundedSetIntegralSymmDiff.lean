/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff

namespace OutwardTopGraph

/-- An actual real-valued bounded measurable test has its integral difference
over two measurable finite-measure sets controlled by the measure of their
symmetric difference. The pointwise bound need hold only on the union. -/
theorem bounded_setIntegral_sub_le_symmDiff {X:Type*} [MeasurableSpace X]
    (μ:Measure X) (S A:Set X) (f:X→ℝ) (M:ℝ) (_hM:0≤M)
    (hS:MeasurableSet S) (hA:MeasurableSet A)
    (hSf:μ S<∞) (hAf:μ A<∞)
    (hf:Measurable f) (hBound:∀ x∈S∪A, |f x|≤M) :
    |(∫ x in S, f x ∂μ) - (∫ x in A, f x ∂μ)| ≤ M*μ.real (S ∆ A) := by
  have hIS : IntegrableOn f S μ := by
    refine IntegrableOn.of_bound hSf hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    simpa only [Real.norm_eq_abs] using hBound x (Or.inl hx)
  have hIA : IntegrableOn f A μ := by
    refine IntegrableOn.of_bound hAf hf.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    simpa only [Real.norm_eq_abs] using hBound x (Or.inr hx)
  have hSsplit := integral_inter_add_sdiff hA hIS
  have hAsplit := integral_inter_add_sdiff hS hIA
  rw [Set.inter_comm A S] at hAsplit
  have heq : (∫ x in S, f x ∂μ) - (∫ x in A, f x ∂μ) =
      (∫ x in S \ A, f x ∂μ) - (∫ x in A \ S, f x ∂μ) := by
    linarith only [hSsplit,hAsplit]
  have hSAf : μ (S \ A)<∞ := (measure_mono sdiff_subset).trans_lt hSf
  have hASf : μ (A \ S)<∞ := (measure_mono sdiff_subset).trans_lt hAf
  have hBSA : |∫ x in S \ A, f x ∂μ|≤M*μ.real (S \ A) := by
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hSAf
    intro x hx
    simpa only [Real.norm_eq_abs] using hBound x (Or.inl hx.1)
  have hBAS : |∫ x in A \ S, f x ∂μ|≤M*μ.real (A \ S) := by
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hASf
    intro x hx
    simpa only [Real.norm_eq_abs] using hBound x (Or.inr hx.1)
  rw [heq]
  calc
    _ ≤ |∫ x in S \ A, f x ∂μ| + |∫ x in A \ S, f x ∂μ| := abs_sub _ _
    _ ≤ M*μ.real (S \ A)+M*μ.real (A \ S) := add_le_add hBSA hBAS
    _ = M*μ.real (S ∆ A) := by
      rw [measureReal_symmDiff_eq hS hA hSf.ne hAf.ne]
      ring

end OutwardTopGraph
#print axioms OutwardTopGraph.bounded_setIntegral_sub_le_symmDiff
