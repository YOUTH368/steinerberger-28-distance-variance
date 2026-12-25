/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeRadialLevel
set_option warningAsError true
noncomputable section
namespace OutwardTopGraph

/-- The transverse radius of the unique scalar negative minimum. -/
def calibratedNegativeVertex (T:ℝ) : ℝ := (1+T^2/2)/T

theorem calibratedNegativeVertex_bounds {T:ℝ} (hT:0<T) (hT2:2<T^2) :
    0<calibratedNegativeVertex T ∧ calibratedNegativeVertex T<T := by
  let c := calibratedNegativeVertex T
  have hc : 0<c := by unfold c calibratedNegativeVertex; positivity
  have hcT : c*T=1+T^2/2 := by unfold c calibratedNegativeVertex; field_simp
  have hct : c<T := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hT.le
    nlinarith only [hm,hcT,hT2]
  exact ⟨hc,hct⟩

/-- Exact square-completion identity within the cone disk. -/
theorem calibrated_negative_vertex_deficit {T u:ℝ} (hu:u≤T) :
    calibratedRadialValue T u+calibratedNegativeDepth T =
      (u-calibratedNegativeVertex T)^2/2 := by
  unfold calibratedRadialValue
  rw [if_pos hu]
  unfold calibratedNegativeDepth calibratedNegativeVertex
  ring

/-- Near-minimal negative signed excess forces closeness to the vertex radius.
The exterior region is excluded as soon as the tolerance is below the depth. -/
theorem calibrated_negative_near_min_radius {T u δ:ℝ}
    (hδ:δ<calibratedNegativeDepth T)
    (h:calibratedRadialValue T u≤-calibratedNegativeDepth T+δ) :
    u≤T ∧ |u-calibratedNegativeVertex T|≤Real.sqrt (2*δ) := by
  have hu : u≤T := by
    by_contra! h'
    unfold calibratedRadialValue at h
    rw [if_neg (not_le.mpr h')] at h
    linarith only [h,hδ]
  have hh := calibrated_negative_vertex_deficit hu
  have hS : (u-calibratedNegativeVertex T)^2≤2*δ := by
    linarith only [h,hh]
  have hδ0 : 0≤2*δ := (sq_nonneg _).trans hS
  refine ⟨hu,?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs,Real.sq_sqrt hδ0]
  exact hS

end OutwardTopGraph
#print axioms OutwardTopGraph.calibratedNegativeVertex_bounds
#print axioms OutwardTopGraph.calibrated_negative_vertex_deficit
#print axioms OutwardTopGraph.calibrated_negative_near_min_radius
