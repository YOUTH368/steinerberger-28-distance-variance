import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff
noncomputable section
namespace GlobalVarianceStability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem symmDiff_integrableOn {A S : Set X} (hA : IntegrableOn f A μ)
    (hS : IntegrableOn f S μ) : IntegrableOn f (A ∆ S) μ := by
  exact (hA.union hS).mono_set (by
    intro x hx
    rw [Set.symmDiff_def] at hx
    rcases hx with hx|hx
    · exact Or.inl hx.1
    · exact Or.inr hx.1)

theorem setIntegral_symmDiff_eq {A S : Set X} (hmA : MeasurableSet A)
    (hmS : MeasurableSet S) (hA : IntegrableOn f A μ)
    (hS : IntegrableOn f S μ) :
    (∫ x in A ∆ S, f x ∂μ) =
      (∫ x in A, f x ∂μ) + (∫ x in S, f x ∂μ) -
      2*(∫ x in A ∩ S, f x ∂μ) := by
  have h1 := integral_inter_add_sdiff hmS hA
  have h2 := integral_inter_add_sdiff hmA hS
  rw [inter_comm S A] at h2
  rw [Set.symmDiff_def, setIntegral_union
    (show Disjoint (A \ S) (S \ A) from Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.1))
    (hmS.diff hmA) (hA.mono_set sdiff_subset) (hS.mono_set sdiff_subset)]
  linarith only [h1,h2]

/-- Unweighted symmetric-difference convergence and convergence of the weighted
integrals imply weighted symmetric-difference convergence whenever the
reference set has finite measure and bounded nonnegative weight. -/
theorem weighted_symmDiff_tendsto {A : ℕ → Set X} {S : Set X}
    (hmA : ∀ n, MeasurableSet (A n)) (hmS : MeasurableSet S)
    (hSfin : μ S < ∞)
    (hA : ∀ n, IntegrableOn f (A n) μ) (hS : IntegrableOn f S μ)
    (hnonneg : ∀ x, 0 ≤ f x)
    (B : ℝ) (_hB : 0 ≤ B) (hbounded : ∀ x ∈ S, f x ≤ B)
    (hΔ : Tendsto (fun n => μ (A n ∆ S)) atTop (𝓝 0))
    (hMoment : Tendsto (fun n => ∫ x in A n, f x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ))) :
    Tendsto (fun n => ∫ x in A n ∆ S, f x ∂μ) atTop (𝓝 0) := by
  have hD : Tendsto (fun n => μ (S \ A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔ
      (fun _ => bot_le) (fun n => measure_mono (by
        intro x hx
        rw [Set.symmDiff_def]
        exact Or.inr hx))
  have hDr : Tendsto (fun n => (μ (S \ A n)).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD
  have hMiss : Tendsto (fun n => ∫ x in S \ A n, f x ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => B*(μ (S \ A n)).toReal) atTop (𝓝 0) from
        by simpa only [mul_zero] using tendsto_const_nhds.mul hDr)
    · exact fun _ => integral_nonneg hnonneg
    · intro n
      have hfin : μ (S \ A n) < ∞ := (measure_mono sdiff_subset).trans_lt hSfin
      have hh := norm_setIntegral_le_of_norm_le_const (f:=f) hfin
        (fun x hx => by rw [Real.norm_of_nonneg (hnonneg x)]; exact hbounded x hx.1)
      rw [Real.norm_of_nonneg (integral_nonneg hnonneg)] at hh
      exact hh
  have hI (n : ℕ) : (∫ x in A n ∩ S, f x ∂μ) =
      (∫ x in S, f x ∂μ) - (∫ x in S \ A n, f x ∂μ) := by
    have hh := integral_inter_add_sdiff (hmA n) hS
    rw [inter_comm S (A n)] at hh
    linarith only [hh]
  have hIl : Tendsto (fun n => ∫ x in A n ∩ S, f x ∂μ) atTop
      (𝓝 (∫ x in S, f x ∂μ)) := by
    simp_rw [hI]
    simpa only [sub_zero] using tendsto_const_nhds.sub hMiss
  simp_rw [fun n => setIntegral_symmDiff_eq (hmA n) hmS (hA n) hS]
  have hconst : Tendsto (fun _ : ℕ => ∫ x in S, f x ∂μ) atTop
      (𝓝 (∫ x in S, f x ∂μ)) := tendsto_const_nhds
  have htwo : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hh := (hMoment.add hconst).sub (htwo.mul hIl)
  convert hh using 1
  ring

theorem weighted_symmDiff_lintegral_tendsto {A : ℕ → Set X} {S : Set X}
    (hmA : ∀ n, MeasurableSet (A n)) (hmS : MeasurableSet S)
    (hSfin : μ S < ∞)
    (hA : ∀ n, IntegrableOn f (A n) μ) (hS : IntegrableOn f S μ)
    (hnonneg : ∀ x, 0 ≤ f x)
    (B : ℝ) (hB : 0 ≤ B) (hbounded : ∀ x ∈ S, f x ≤ B)
    (hΔ : Tendsto (fun n => μ (A n ∆ S)) atTop (𝓝 0))
    (hMoment : Tendsto (fun n => ∫ x in A n, f x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ))) :
    Tendsto (fun n => ∫⁻ x in A n ∆ S, ENNReal.ofReal (f x) ∂μ) atTop (𝓝 0) := by
  have hh (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (symmDiff_integrableOn (hA n) hS)
    (Eventually.of_forall hnonneg)
  simp_rw [← hh]
  have ht := weighted_symmDiff_tendsto hmA hmS hSfin hA hS hnonneg B hB hbounded hΔ hMoment
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

#print axioms weighted_symmDiff_tendsto
#print axioms weighted_symmDiff_lintegral_tendsto
end GlobalVarianceStability
