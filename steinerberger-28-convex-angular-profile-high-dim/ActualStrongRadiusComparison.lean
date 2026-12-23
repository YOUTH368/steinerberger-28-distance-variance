/- SPDX-License-Identifier: MIT -/
import BandBase
import RadialPotentialComparison
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter VarianceCut VarianceKernelAverage VarianceRegularizedAverage
open VarianceMixtureScalar RadiusLawFubini
namespace VarianceMixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Same-second-moment actual variance comparison. Only the positive mean
of the scale law is used here; no inverse cap or equality mechanism is needed. -/
theorem pair_variance_ge_of_radius_law_sameMoment
    (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure η] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hα : Integrable (fun z : E => ‖z‖) α)
    (hβ : Integrable (fun z : E => ‖z‖) β)
    (hα₂ : Integrable (fun z : E => ‖z‖^2) α)
    (hβ₂ : Integrable (fun z : E => ‖z‖^2) β)
    (hαc : (∫ z : E, z ∂α) = 0)
    (hβc : (∫ z : E, z ∂β) = 0)
    (hd : 4 ≤ Module.finrank ℝ E)
    (hrot : ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β)
    (hs0 : ∀ᵐ s ∂ν, 0 ≤ s) (hsI : Integrable (fun s : ℝ => s) ν)
    (hmpos : 0 < ∫ s, s ∂ν)
    (e : E) (he : ‖e‖ = 1) (hLaw : RadiusLawFubini.RadiusLaw α η ν)
    (hmap : β = η.map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x)) :
    (∫ s,s ∂ν)*pairDistanceVariance η ≤ pairDistanceVariance α := by
  let P (r : ℝ) := distancePotential β (r • e)
  let m : ℝ := ∫ s, s ∂ν
  have hP : Continuous P := (potential_lipschitz β hβ).continuous.comp (by fun_prop)
  have hC : ConcaveOn ℝ (Ici 0) (fun s => P (Real.sqrt s)) :=
    (strictConcaveOn_kernelAverage_norm_squared_radius β hβ hd hrot e he).concaveOn
  have hrad (x : E) : distancePotential β x = P ‖x‖ := by
    apply potential_eq_of_norm_eq β hrot
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),he,mul_one]
  have hA : Integrable (fun x : E => P ‖x‖) α :=
    (integrable_distancePotential α β hα hβ).congr (Eventually.of_forall hrad)
  have hB : Integrable (fun x : E => P ‖x‖) β :=
    (integrable_distancePotential β β hβ hβ).congr (Eventually.of_forall hrad)
  have hEA : (∫ x, distancePotential β x ∂α) = ∫ x, P ‖x‖ ∂α :=
    integral_congr_ae (Eventually.of_forall hrad)
  have hEB : (∫ x, distancePotential β x ∂β) = ∫ x, P ‖x‖ ∂β :=
    integral_congr_ae (Eventually.of_forall hrad)
  have hBself : (∫ x, P ‖x‖ ∂β) = innerSpaceMean β β :=
    hEB.symm.trans (potential_integral β β hβ hβ)
  have hNeg := distance_mean_deficit α β hα hβ
  rw [hEA,potential_integral β β hβ hβ] at hNeg
  have hmA : 0 ≤ innerSpaceMean α α := integral_nonneg fun _ => norm_nonneg _
  have hmapmeas : Measurable (fun x : E => Real.sqrt m • x) := by fun_prop
  have hβQ : (∫ x, ‖x‖^2 ∂β) = m*(∫ x, ‖x‖^2 ∂η) := by
    rw [hmap,integral_map hmapmeas.aemeasurable (by fun_prop)]
    have hm0 : 0 ≤ m := hmpos.le
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg m),mul_pow,Real.sq_sqrt hm0]
    rw [integral_const_mul]
  have hQ : (∫ x, ‖x‖^2 ∂α) = ∫ x, ‖x‖^2 ∂β :=
    (RadiusLawFubini.radial_law_second_moment α η ν hs0 hLaw).trans hβQ.symm
  have hcross := RadialPotentialComparison.cross_test_le_dilation α β η ν hLaw
    hs0 hsI P hP hC hA hB hmap
  rw [hBself] at hcross
  have hO : 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean β β)^2 ≤
      2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 :=
    VarianceMixtureScalar.variance_comparison hmA hNeg hcross
  have hobjA := centered_objective_eq_pair_variance α hα hα₂ hαc
  have hobjB := centered_objective_eq_pair_variance β hβ hβ₂ hβc
  change centeredVarianceObj β ≤ 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 at hO
  rw [← hQ] at hO
  change centeredVarianceObj β ≤ centeredVarianceObj α at hO
  rw [hobjA,hobjB] at hO
  have hO' : pairDistanceVariance β ≤ pairDistanceVariance α := hO
  have hscale : pairDistanceVariance β = m*pairDistanceVariance η := by
    rw [hmap,pairDistanceVariance_map_positive_smul η (Real.sqrt_pos.2 hmpos),Real.sq_sqrt hmpos.le]
  rw [hscale] at hO'
  exact hO'

#print axioms pair_variance_ge_of_radius_law_sameMoment
end VarianceMixture
