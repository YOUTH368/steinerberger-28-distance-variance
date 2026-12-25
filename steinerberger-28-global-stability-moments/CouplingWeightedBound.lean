/- SPDX-License-Identifier: MIT -/
import CouplingInf
set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped ENNReal symmDiff
namespace GlobalVarianceStability
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The sum of symmetric-difference mass and squared quadratic transport
cost is bounded by twice the mass-plus-quadratic-weighted discrepancy.
No finite moment is needed for this extended-real inequality. -/
theorem restricted_set_mass_transport_bound (μ : Measure E) {A S : Set E}
    (hmA : MeasurableSet A) (hmS : MeasurableSet S)
    (hA : μ A=1) (hS : μ S=1) :
    μ (A ∆ S) + couplingSquaredCost (μ.restrict A) (μ.restrict S) ≤
      2*(μ (A ∆ S)+(∫⁻ x in A ∆ S, radialCost x ∂μ)) := by
  calc
    _ ≤ μ (A ∆ S)+2*(∫⁻ x in A ∆ S,radialCost x ∂μ) :=
      add_le_add_right (restricted_set_squared_transport_bound μ hmA hmS hA hS) _
    _ ≤ 2*μ (A ∆ S)+2*(∫⁻ x in A ∆ S,radialCost x ∂μ) := by
      apply add_le_add_left
      calc
        μ (A ∆ S) = 1*μ (A ∆ S) := by rw [one_mul]
        _ ≤ 2*μ (A ∆ S) := mul_le_mul' (by norm_num : (1:ℝ≥0∞)≤2) le_rfl
    _ = _ := (mul_add _ _ _).symm

theorem restricted_set_mass_transport_lt (μ : Measure E) {A S : Set E}
    (hmA : MeasurableSet A) (hmS : MeasurableSet S)
    (hA : μ A=1) (hS : μ S=1)
    {ε:ℝ≥0∞}
    (h : μ (A ∆ S)+(∫⁻ x in A ∆ S,radialCost x ∂μ)<ε/2) :
    μ (A ∆ S)+couplingSquaredCost (μ.restrict A) (μ.restrict S)<ε := by
  have h₂ := ENNReal.mul_lt_mul_left (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠∞) h
  rw [ENNReal.div_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠∞)] at h₂
  exact (restricted_set_mass_transport_bound μ hmA hmS hA hS).trans_lt (by simpa only [mul_comm] using h₂)

end GlobalVarianceStability
#print axioms GlobalVarianceStability.restricted_set_mass_transport_bound
#print axioms GlobalVarianceStability.restricted_set_mass_transport_lt
