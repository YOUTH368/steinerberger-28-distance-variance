/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The centroid of any measurable centrally symmetric ambient body is
zero, by exact negation invariance of normalized Haar volume. -/
theorem centrally_symmetric_centroid_zero (K:Set E) (_hK:MeasurableSet K)
    (hSym:∀ x∈K,-x∈K) : (∫ x:E,x ∂normalizedVolume K)=0 := by
  let η := normalizedVolume K
  let N := LinearIsometryEquiv.neg ℝ (E:=E)
  have hpre : N ⁻¹' K=K := by
    ext x
    change -x∈K ↔ x∈K
    constructor
    · intro hx
      simpa only [neg_neg] using hSym (-x) hx
    · exact hSym x
  have hneg : η.map (fun x : E => -x)=η := by
    change η.map N=η
    unfold η normalizedVolume
    rw [Measure.map_smul]
    congr 1
    calc
      ((volume : Measure E).restrict K).map N =
        ((volume : Measure E).restrict (N ⁻¹' K)).map N := by rw [hpre]
      _ = ((volume : Measure E).map N).restrict K :=
        (Measure.restrict_map N.continuous.measurable _hK).symm
      _ = _ := by rw [N.measurePreserving.map_eq]
  have hh : (∫ x:E,x ∂η)=∫ x:E,-x ∂η := calc
    _ = ∫ x:E,x ∂η.map (fun y:E=>-y) := by rw [hneg]
    _ = _ := integral_map continuous_neg.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
  rw [integral_neg] at hh
  have h2 : (2:ℝ) • (∫ x:E,x ∂η)=0 := by
    rw [two_smul]
    nth_rewrite 1 [hh]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
end ConvexDistancePolar
#print axioms ConvexDistancePolar.centrally_symmetric_centroid_zero
