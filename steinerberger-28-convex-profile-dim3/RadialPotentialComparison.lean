/- SPDX-License-Identifier: MIT -/
import MixtureJensenScalar
import RadialLawFubini
import InverseMomentCap
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter VarianceMixtureScalar RadiusLawFubini
namespace RadialPotentialComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Scalar radial-potential comparison for two probabilities, one of
which has a norm-product law and the other is the matching dilation.
This does not assume any geometric symmetry of the competitor. -/
theorem cross_test_le_dilation
    (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure η]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hLaw : RadiusLaw α η ν)
    (hs : ∀ᵐ s ∂ν, 0 ≤ s) (hsI : Integrable (fun s : ℝ => s) ν)
    (P : ℝ → ℝ) (hP : Continuous P)
    (hC : ConcaveOn ℝ (Ici 0) (fun s => P (Real.sqrt s)))
    (hA : Integrable (fun x : E => P ‖x‖) α)
    (hB : Integrable (fun x : E => P ‖x‖) β)
    (hmap : β = η.map (fun x : E => Real.sqrt (∫ s,s ∂ν) • x)) :
    (∫ x, P ‖x‖ ∂α) ≤ ∫ x, P ‖x‖ ∂β := by
  let m := ∫ s, s ∂ν
  let D (s : ℝ) := P (Real.sqrt s)
  have hm : 0 ≤ m := integral_nonneg_of_ae hs
  have hD : Continuous D := hP.comp Real.continuous_sqrt
  have hscale (s : ℝ) (x : E) (h : 0 ≤ s) :
      P (Real.sqrt s*‖x‖) = D (s*‖x‖^2) := by
    unfold D
    rw [Real.sqrt_mul h, Real.sqrt_sq (norm_nonneg x)]
  obtain ⟨_,hsi,hou,hcross⟩ := radial_test_integral α η ν hLaw P hP hA
  have hmapmeas : Measurable (fun x : E => Real.sqrt m • x) := by fun_prop
  have hB' : Integrable (fun x : E => P ‖x‖) (η.map (fun x : E => Real.sqrt m • x)) := by
    rw [← hmap]
    exact hB
  have hB'' := (integrable_map_measure (hP.comp continuous_norm).aestronglyMeasurable
    hmapmeas.aemeasurable).1 hB'
  have hBcomp : Integrable (fun x : E => P ‖Real.sqrt m • x‖) η := hB''
  have hInt : Integrable (fun x : E => P (Real.sqrt m*‖x‖)) η := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using hBcomp
  have hJ : (∫ x, ∫ s, P (Real.sqrt s*‖x‖) ∂ν ∂η) ≤
      ∫ x, P (Real.sqrt m*‖x‖) ∂η := by
    apply integral_mono_ae hou hInt
    filter_upwards [hsi] with x hx
    have hg : Integrable (fun s : ℝ => D (s*‖x‖^2)) ν := hx.congr (by
      filter_upwards [hs] with s h
      exact hscale s x h)
    have hj := Jensen_smul_nonneg ν D hD hC _ (sq_nonneg ‖x‖) hs hsI hg
    have hL : (∫ s, P (Real.sqrt s*‖x‖) ∂ν) = ∫ s,D (s*‖x‖^2) ∂ν :=
      integral_congr_ae (hs.mono fun s h => hscale s x h)
    rw [hL,hscale m x hm]
    exact hj
  have hE : (∫ x, P (Real.sqrt m*‖x‖) ∂η) = ∫ x, P ‖x‖ ∂β := by
    calc
      _ = ∫ x, P ‖Real.sqrt m • x‖ ∂η := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = ∫ x, P ‖x‖ ∂(η.map (fun x : E => Real.sqrt m • x)) :=
        (integral_map hmapmeas.aemeasurable (hP.comp continuous_norm).aestronglyMeasurable).symm
      _ = _ := by rw [← hmap]
  rw [hcross,← hE]
  exact hJ

/-- Generic potential and strict negative-type inequalities imply the
comparison of centered variance objectives with a matching dilation. -/
theorem centered_objective_compare
    (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure η]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hLaw : RadiusLaw α η ν)
    (hs : ∀ᵐ s ∂ν, 0 ≤ s) (hsI : Integrable (fun s : ℝ => s) ν)
    (P : ℝ → ℝ) (hP : Continuous P)
    (hC : ConcaveOn ℝ (Ici 0) (fun s => P (Real.sqrt s)))
    (hA : Integrable (fun x : E => P ‖x‖) α)
    (hB : Integrable (fun x : E => P ‖x‖) β)
    (hmap : β = η.map (fun x : E => Real.sqrt (∫ s,s ∂ν) • x))
    (mA mB Q : ℝ) (hmA : 0 ≤ mA)
    (hBself : (∫ x, P ‖x‖ ∂β) = mB)
    (hNeg : mA-mB ≤ 2*((∫ x, P ‖x‖ ∂α)-mB))
    (hNegStrict : α ≠ β → mA-mB < 2*((∫ x, P ‖x‖ ∂α)-mB)) :
    2*Q-mB^2 ≤ 2*Q-mA^2 ∧ (α ≠ β → 2*Q-mB^2 < 2*Q-mA^2) := by
  have hcross := cross_test_le_dilation α β η ν hLaw hs hsI P hP hC hA hB hmap
  rw [hBself] at hcross
  exact ⟨variance_comparison hmA hNeg hcross,
    fun hne => variance_comparison_strict hmA (hNegStrict hne) hcross⟩

#print axioms cross_test_le_dilation
#print axioms centered_objective_compare
end RadialPotentialComparison
