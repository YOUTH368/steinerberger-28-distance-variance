/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace RadiusLawFubini
variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E]

def RadiusLaw (α η : Measure E) (ν : Measure ℝ) : Prop :=
  α.map (fun x : E => ‖x‖) =
    (ν.prod η).map (fun z : ℝ × E => Real.sqrt z.1*‖z.2‖)

/-- Actual product integrability and Fubini from a radial norm law,
for every continuous radial test integrable against the original law. -/
theorem radial_test_integral
    (α η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure η]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hLaw : RadiusLaw α η ν)
    (P : ℝ → ℝ) (hP : Continuous P) (hInt : Integrable (fun x : E => P ‖x‖) α) :
    Integrable (fun z : ℝ × E => P (Real.sqrt z.1*‖z.2‖)) (ν.prod η) ∧
    (∀ᵐ x : E ∂η, Integrable (fun s : ℝ => P (Real.sqrt s*‖x‖)) ν) ∧
    Integrable (fun x : E => ∫ s, P (Real.sqrt s*‖x‖) ∂ν) η ∧
    (∫ x, P ‖x‖ ∂α) = ∫ x, ∫ s, P (Real.sqrt s*‖x‖) ∂ν ∂η := by
  let H (z : ℝ × E) := Real.sqrt z.1*‖z.2‖
  have hH : Measurable H := by unfold H; fun_prop
  have hNorm : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  have hImap : Integrable P (α.map (fun x : E => ‖x‖)) :=
    (integrable_map_measure hP.aestronglyMeasurable hNorm.aemeasurable).2 hInt
  change α.map (fun x : E => ‖x‖) = (ν.prod η).map H at hLaw
  rw [hLaw] at hImap
  have hIprod : Integrable (fun z : ℝ×E => P (H z)) (ν.prod η) :=
    (integrable_map_measure hP.aestronglyMeasurable hH.aemeasurable).1 hImap
  refine ⟨hIprod,hIprod.prod_left_ae,hIprod.integral_prod_right,?_⟩
  calc
    _ = ∫ r, P r ∂(α.map (fun x : E => ‖x‖)) :=
      (integral_map hNorm.aemeasurable hP.aestronglyMeasurable).symm
    _ = ∫ r, P r ∂((ν.prod η).map H) := by rw [hLaw]
    _ = ∫ z, P (H z) ∂ν.prod η :=
      integral_map hH.aemeasurable hP.aestronglyMeasurable
    _ = _ := integral_prod_symm _ hIprod

/-- Actual second moment factorization; no centering assumption is needed. -/
theorem radial_law_second_moment
    (α η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure η]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ s ∂ν, 0 ≤ s) (hLaw : RadiusLaw α η ν) :
    (∫ x, ‖x‖^2 ∂α) = (∫ s,s ∂ν)*(∫ x, ‖x‖^2 ∂η) := by
  let H (z : ℝ × E) := Real.sqrt z.1*‖z.2‖
  have hH : Measurable H := by unfold H; fun_prop
  have hF : ∀ᵐ z : ℝ × E ∂ν.prod η, (H z)^2 = z.1*‖z.2‖^2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := η)).tendsto_ae.eventually hs] with z hz
    dsimp [H]
    rw [mul_pow,Real.sq_sqrt hz]
  change α.map (fun x : E => ‖x‖) = (ν.prod η).map H at hLaw
  calc
    _ = ∫ r : ℝ, r^2 ∂(α.map (fun x : E => ‖x‖)) :=
      (integral_map continuous_norm.measurable.aemeasurable (by fun_prop)).symm
    _ = ∫ r : ℝ, r^2 ∂((ν.prod η).map H) := by rw [hLaw]
    _ = ∫ z, (H z)^2 ∂ν.prod η := integral_map hH.aemeasurable (by fun_prop)
    _ = ∫ z : ℝ × E, z.1*‖z.2‖^2 ∂ν.prod η := integral_congr_ae hF
    _ = _ := integral_prod_mul (μ := ν) (ν := η) (fun s : ℝ => s) (fun x : E => ‖x‖^2)

#print axioms radial_test_integral
#print axioms radial_law_second_moment
end RadiusLawFubini
