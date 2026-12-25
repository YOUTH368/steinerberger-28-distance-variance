/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Real
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace OutwardTopGraph
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}

/-- Two sets between a common inner and outer measurable budget differ
only in the outer-minus-inner shell; the sets themselves need not be
assumed measurable for this estimate. -/
theorem measureReal_symmDiff_le_common_sandwich {I O S A:Set X}
    (hIS:I⊆S) (hIA:I⊆A) (hSO:S⊆O) (hAO:A⊆O)
    (hIm:MeasurableSet I) (hOf:μ O≠∞) :
    μ.real (S ∆ A)≤μ.real O-μ.real I := by
  have hsub : S ∆ A⊆O\I := by
    intro x hx
    change x∈(S\A)∪(A\S) at hx
    rcases hx with hh|hh
    · exact ⟨hSO hh.1,fun hi=>hh.2 (hIA hi)⟩
    · exact ⟨hAO hh.1,fun hi=>hh.2 (hIS hi)⟩
  have hIO : I⊆O := hIS.trans hSO
  have hfin : μ (O\I)≠∞ := measure_ne_top_of_subset sdiff_subset hOf
  exact (measureReal_mono hsub hfin).trans_eq (measureReal_sdiff hIO hIm hOf)

/-- Divide by a strictly positive normalizer to obtain the normalized
absolute symmetric-difference budget. -/
theorem normalized_symmDiff_le_common_sandwich {I O S A:Set X} {c:ℝ}
    (hc:0<c) (hIS:I⊆S) (hIA:I⊆A) (hSO:S⊆O) (hAO:A⊆O)
    (hIm:MeasurableSet I) (hOf:μ O≠∞) :
    μ.real (S ∆ A)/c≤μ.real O/c-μ.real I/c := by
  rw [←sub_div]
  exact div_le_div_of_nonneg_right (measureReal_symmDiff_le_common_sandwich hIS hIA hSO hAO hIm hOf) hc.le

end OutwardTopGraph
#print axioms OutwardTopGraph.measureReal_symmDiff_le_common_sandwich
#print axioms OutwardTopGraph.normalized_symmDiff_le_common_sandwich
