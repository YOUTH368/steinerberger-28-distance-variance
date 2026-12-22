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

abbrev HasRadiusLaw (α η : Measure E) (ν : Measure ℝ) : Prop :=
  RadiusLawFubini.RadiusLaw α η ν

/-- The actual pair-distance variance comparison and equality rigidity
from the actual norm-product law and inverse squared-scale moment cap.
The geometric construction of that law is separate. -/
theorem pair_variance_ge_of_actual_radius_law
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
    (hs : ∀ᵐ s ∂ν, 0 < s) (hsI : Integrable (fun s : ℝ => s) ν)
    (b k : ℝ) (hb : 0 < b) (hk : 0 < k)
    (hInv : Integrable (fun s : ℝ => s^(-b)) ν)
    (hCap : (∫ s, s^(-b) ∂ν) ≤ k^(-b))
    (e : E) (he : ‖e‖ = 1) (hLaw : HasRadiusLaw α η ν)
    (hmap : β = η.map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x))
    (hV : 0 < pairDistanceVariance η) :
    pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) ≤ pairDistanceVariance α ∧
      (∫ s,s ∂ν)*pairDistanceVariance η ≤ pairDistanceVariance α ∧
      (pairDistanceVariance α = pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) →
        α = η.map (fun x : E => Real.sqrt k • x)) := by
  let P (r : ℝ) := distancePotential β (r • e)
  let m : ℝ := ∫ s, s ∂ν
  have hm : k ≤ m := mean_ge_of_inverse_power_cap ν b k hb hk hs hsI hInv hCap
  have hmpos : 0 < m := hk.trans_le hm
  have hs0 : ∀ᵐ s ∂ν, 0 ≤ s := hs.mono fun _ h => h.le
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
  have hNegS (hne : α ≠ β) := distance_mean_deficit_strict α β hα hβ hne
  have hNegS' : α ≠ β → innerSpaceMean α α - innerSpaceMean β β <
      2*((∫ x, P ‖x‖ ∂α)-innerSpaceMean β β) := by
    intro hn
    have h := hNegS hn
    rwa [hEA,potential_integral β β hβ hβ] at h
  have hmA : 0 ≤ innerSpaceMean α α := integral_nonneg fun _ => norm_nonneg _
  have hmapmeas : Measurable (fun x : E => Real.sqrt m • x) := by fun_prop
  have hβQ : (∫ x, ‖x‖^2 ∂β) = m*(∫ x, ‖x‖^2 ∂η) := by
    rw [hmap,integral_map hmapmeas.aemeasurable (by fun_prop)]
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hmpos.le]
    rw [integral_const_mul]
  have hQ : (∫ x, ‖x‖^2 ∂α) = ∫ x, ‖x‖^2 ∂β :=
    (RadiusLawFubini.radial_law_second_moment α η ν hs0 hLaw).trans hβQ.symm
  obtain ⟨hO,hStrict⟩ := RadialPotentialComparison.centered_objective_compare
    α β η ν hLaw hs0 hsI P hP hC hA hB hmap
    (innerSpaceMean α α) (innerSpaceMean β β) (∫ x, ‖x‖^2 ∂β) hmA hBself hNeg hNegS'
  have hobjA := centered_objective_eq_pair_variance α hα hα₂ hαc
  have hobjB := centered_objective_eq_pair_variance β hβ hβ₂ hβc
  change centeredVarianceObj β ≤ 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 at hO
  rw [← hQ] at hO
  change centeredVarianceObj β ≤ centeredVarianceObj α at hO
  rw [hobjA,hobjB] at hO
  have hO' : pairDistanceVariance β ≤ pairDistanceVariance α := hO
  have hStrict' : α ≠ β → pairDistanceVariance β < pairDistanceVariance α := by
    intro hn
    have h := hStrict hn
    change centeredVarianceObj β < 2*(∫ x, ‖x‖^2 ∂β)-(innerSpaceMean α α)^2 at h
    rw [← hQ] at h
    change centeredVarianceObj β < centeredVarianceObj α at h
    rwa [hobjA,hobjB] at h
  have hscale : pairDistanceVariance β = m*pairDistanceVariance η := by
    rw [hmap,pairDistanceVariance_map_positive_smul η (Real.sqrt_pos.2 hmpos),Real.sq_sqrt hmpos.le]
  have hkScale : pairDistanceVariance (η.map (fun x : E => Real.sqrt k • x)) =
      k*pairDistanceVariance η := by
    rw [pairDistanceVariance_map_positive_smul η (Real.sqrt_pos.2 hk),Real.sq_sqrt hk.le]
  rw [hscale] at hO'
  refine ⟨?_,hO',?_⟩
  · rw [hkScale]
    exact (mul_le_mul_of_nonneg_right hm hV.le).trans hO'
  · intro heq
    have hmk : m = k := by
      rw [hkScale] at heq
      exact le_antisymm ((mul_le_mul_iff_left₀ hV).mp (hO'.trans_eq heq)) hm
    have hβeq : β = η.map (fun x : E => Real.sqrt k • x) := by
      calc
        _ = η.map (fun x : E => Real.sqrt m • x) := hmap
        _ = _ := by rw [hmk]
    by_contra! hn
    have hs := hStrict' (by simpa only [hβeq] using hn)
    rw [hβeq,heq] at hs
    exact (lt_irrefl _) hs

#print axioms pair_variance_ge_of_actual_radius_law
end VarianceMixture
