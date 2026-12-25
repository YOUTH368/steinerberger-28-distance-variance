/- SPDX-License-Identifier: MIT -/
import BoundedSetIntegralSymmDiff
import Mathlib.Topology.Algebra.Order.Field
set_option warningAsError true
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology symmDiff
namespace OutwardTopGraph

/-- A normalized symmetric-difference limit controls every uniformly bounded
measurable real test on moving measurable spaces. Only scalar integral
differences are compared, with no identification of the spaces required. -/
theorem moving_normalized_setIntegral_diff_tendsto
    {ι:Type*} {l:Filter ι}
    (X:ι→Type*) [∀ i,MeasurableSpace (X i)]
    (μ:∀ i,Measure (X i)) (S A:∀ i,Set (X i)) (f:∀ i,X i→ℝ)
    (D:ι→ℝ) (M:ℝ) (hM:0≤M)
    (hD:∀ᶠ i in l,0<D i)
    (hData:∀ᶠ i in l,MeasurableSet (S i) ∧ MeasurableSet (A i) ∧
      μ i (S i)<∞ ∧ μ i (A i)<∞ ∧ Measurable (f i) ∧
      ∀ x∈S i∪A i,|f i x|≤M)
    (hV:Tendsto (fun i=>(μ i).real (S i ∆ A i)/D i) l (𝓝 0)) :
    Tendsto (fun i=>((∫ x in S i,f i x ∂μ i) -
      (∫ x in A i,f i x ∂μ i))/D i) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) ?_
    (by simpa using hV.const_mul M)
  filter_upwards [hD,hData] with i hi hd
  rcases hd with ⟨hS,hA,hSf,hAf,hf,hBound⟩
  have hb := bounded_setIntegral_sub_le_symmDiff
    (μ i) (S i) (A i) (f i) M hM hS hA hSf hAf hf hBound
  rw [abs_div,abs_of_pos hi]
  exact (div_le_div_of_nonneg_right hb hi.le).trans_eq (mul_div_assoc _ _ _)

end OutwardTopGraph
#print axioms OutwardTopGraph.moving_normalized_setIntegral_diff_tendsto
