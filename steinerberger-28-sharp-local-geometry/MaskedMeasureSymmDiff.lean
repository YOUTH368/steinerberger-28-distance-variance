/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Real
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace OutwardTopGraph
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}

/-- A common measurable mask cannot increase the difference of volumes
beyond the measure of the full symmetric difference. -/
theorem abs_measureReal_inter_sub_le_symmDiff {S A B:Set X}
    (hSm:MeasurableSet S) (hAm:MeasurableSet A) (hBm:MeasurableSet B)
    (hSf:μ S≠∞) (hAf:μ A≠∞) :
    |μ.real (S∩B)-μ.real (A∩B)|≤μ.real (S ∆ A) := by
  let U := S∩B
  let V := A∩B
  have hUm : MeasurableSet U := hSm.inter hBm
  have hVm : MeasurableSet V := hAm.inter hBm
  have hUf : μ U≠∞ := measure_ne_top_of_subset inter_subset_left hSf
  have hVf : μ V≠∞ := measure_ne_top_of_subset inter_subset_left hAf
  have hU := measureReal_inter_add_sdiff (μ:=μ) (s:=U) hVm hUf
  have hV := measureReal_inter_add_sdiff (μ:=μ) (s:=V) hUm hVf
  rw [inter_comm V U] at hV
  have hL : |μ.real U-μ.real V|≤μ.real (U ∆ V) := by
    rw [measureReal_symmDiff_eq hUm hVm hUf hVf]
    apply abs_le.mpr
    constructor <;> linarith only [hU,hV,measureReal_nonneg (μ:=μ) (s:=U\V),
      measureReal_nonneg (μ:=μ) (s:=V\U)]
  have hSub : U ∆ V⊆S ∆ A := by
    intro x hx
    change x∈(U\V)∪(V\U) at hx
    change x∈(S\A)∪(A\S)
    rcases hx with h | h
    · exact Or.inl ⟨h.1.1,fun hA=>h.2 ⟨hA,h.1.2⟩⟩
    · exact Or.inr ⟨h.1.1,fun hS=>h.2 ⟨hS,h.1.2⟩⟩
  exact hL.trans (measureReal_mono hSub (measure_symmDiff_ne_top hSf hAf))

theorem normalized_abs_measureReal_inter_sub_le_symmDiff {S A B:Set X} {c:ℝ}
    (hc:0<c)
    (hSm:MeasurableSet S) (hAm:MeasurableSet A) (hBm:MeasurableSet B)
    (hSf:μ S≠∞) (hAf:μ A≠∞) :
    |μ.real (S∩B)/c-μ.real (A∩B)/c|≤μ.real (S ∆ A)/c := by
  rw [←sub_div,abs_div,abs_of_pos hc]
  exact div_le_div_of_nonneg_right
    (abs_measureReal_inter_sub_le_symmDiff hSm hAm hBm hSf hAf) hc.le

end OutwardTopGraph
#print axioms OutwardTopGraph.abs_measureReal_inter_sub_le_symmDiff
#print axioms OutwardTopGraph.normalized_abs_measureReal_inter_sub_le_symmDiff
