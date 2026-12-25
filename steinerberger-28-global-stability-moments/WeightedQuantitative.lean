import WeightedSymmDiff

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff
noncomputable section
namespace GlobalVarianceStability
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- Explicit bound by the difference of total weighted integrals and the
missing mass inside the bounded reference set. No bound on the competing
set is required. -/
theorem weighted_symmDiff_le_moment_error {A S : Set X}
    (hmA : MeasurableSet A) (hmS : MeasurableSet S)
    (hSfin : μ S < ∞)
    (hA : IntegrableOn f A μ) (hS : IntegrableOn f S μ)
    (hnonneg : ∀ x, 0 ≤ f x) {B : ℝ} (hbounded : ∀ x ∈ S, f x ≤ B) :
    (∫ x in A ∆ S, f x ∂μ) ≤
      |(∫ x in A, f x ∂μ) - (∫ x in S, f x ∂μ)| +
      2*B*(μ.real (S\A)) := by
  have h1 := setIntegral_symmDiff_eq hmA hmS hA hS
  have h2 := integral_inter_add_sdiff hmA hS
  rw [inter_comm S A] at h2
  have hfin : μ (S\A) < ∞ := (measure_mono sdiff_subset).trans_lt hSfin
  have h3 := norm_setIntegral_le_of_norm_le_const (f:=f) hfin
    (fun x hx => by rw [Real.norm_of_nonneg (hnonneg x)]; exact hbounded x hx.1)
  rw [Real.norm_of_nonneg (integral_nonneg hnonneg)] at h3
  have h4 := le_abs_self ((∫ x in A, f x ∂μ)-(∫ x in S, f x ∂μ))
  nlinarith only [h1,h2,h3,h4]

#print axioms weighted_symmDiff_le_moment_error
end GlobalVarianceStability
