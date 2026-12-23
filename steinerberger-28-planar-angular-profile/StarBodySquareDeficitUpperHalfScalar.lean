/- SPDX-License-Identifier: MIT -/
import StarBodySquareDeficitScalar
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar

/-- Cauchy--Schwarz in a finite-measure restriction, in cross-multiplied
form including the zero-mass case. -/
theorem setIntegral_square_cross_lower {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsFiniteMeasure σ] (S : Set A) (_hS : MeasurableSet S)
    (f : A → ℝ) (hf : IntegrableOn f S σ) (hf2 : IntegrableOn (fun u => f u^2) S σ) :
    (∫ u in S, f u ∂σ)^2 ≤ σ.real S * (∫ u in S, f u^2 ∂σ) := by
  by_cases h0 : σ S = 0
  · simp [Measure.real,h0,Measure.restrict_eq_zero.mpr h0]
  · let μ := (σ S)⁻¹ • σ.restrict S
    let p := (σ S).toReal
    have hp : 0 < p := ENNReal.toReal_pos h0 (measure_ne_top σ S)
    let _ : IsProbabilityMeasure μ := ⟨by
      rw [show μ univ = (σ S)⁻¹ * σ S by
        simp [μ, Measure.smul_apply, smul_eq_mul],
        ENNReal.inv_mul_cancel h0 (measure_ne_top σ S)]⟩
    have hfi : Integrable f μ := hf.smul_measure (ENNReal.inv_ne_top.mpr h0)
    have hf2i : Integrable (fun u => f u^2) μ := hf2.smul_measure (ENNReal.inv_ne_top.mpr h0)
    have hJ := (Even.convexOn_pow (𝕜:=ℝ) (show Even (2:ℕ) by decide)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      hfi hf2i
    change (∫ u, f u ∂μ)^2 ≤ ∫ u, f u^2 ∂μ at hJ
    unfold μ at hJ
    simp_rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hJ
    change (p⁻¹*(∫ u in S, f u ∂σ))^2 ≤ p⁻¹*(∫ u in S, f u^2 ∂σ) at hJ
    change _ ≤ p * _
    have hh := mul_le_mul_of_nonneg_left hJ (sq_nonneg p)
    have hL : p^2*(p⁻¹*(∫ u in S, f u ∂σ))^2 = (∫ u in S, f u ∂σ)^2 := by
      field_simp [hp.ne']
    have hR : p^2*(p⁻¹*(∫ u in S, f u^2 ∂σ)) = p*(∫ u in S, f u^2 ∂σ) := by
      field_simp [hp.ne']
    rw [hL,hR] at hh
    exact hh

/-- Above half the missing-volume range, the two-bin Jensen/Cauchy
bound improves the factor-four inequality. The cross-multiplied
form avoids an artificial denominator assumption at the endpoint. -/
theorem bounded_square_moment_missing_upper_half {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (g : A → ℝ)
    (hg : Measurable g) (hb : ∀ u, g u ∈ Icc 0 1) :
    let v := ∫ u, g u ∂σ
    let w := v - ∫ u, min (g u) v ∂σ
    0 < v → v ≤ 2*w →
      v^2*w ≤ (v-w)*((∫ u, g u^2 ∂σ)-v^2) := by
  dsimp only
  let v := ∫ u, g u ∂σ
  let w := v - ∫ u, min (g u) v ∂σ
  intro hv hvw
  have hw : 0 < w := by linarith
  have hgI : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hb u).1]; exact (hb u).2)
  have hv1 : v ≤ 1 := by
    have h := integral_mono hgI (integrable_const (1:ℝ)) fun x => (hb x).2
    simpa [v] using h
  have hg2I : Integrable (fun u => g u^2) σ := Integrable.of_bound
    (hg.pow_const 2).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hb u).1 (hb u).2)
  have hmI : Integrable (fun u => min (g u) v) σ := Integrable.of_bound
    (hg.min measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (le_min (hb u).1 hv.le)]
      exact (min_le_left _ _).trans (hb u).2)
  let S := {u : A | g u ≤ v}
  have hS : MeasurableSet S := measurableSet_le hg measurable_const
  let p := σ.real S
  let q := σ.real Sᶜ
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hpq : p+q = 1 := by
    have h := measureReal_add_measureReal_compl (μ:=σ) hS
    simpa [p,q,Measure.real] using h
  let f (u : A) := v-g u
  have hfI : Integrable f σ := (integrable_const v).sub hgI
  have hf2I : Integrable (fun u => f u^2) σ := Integrable.of_bound
    (((measurable_const (a:=v)).sub hg).pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by
      have hu := hb u
      have habs : |f u| ≤ 1 := by unfold f; exact abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) habs)
  have hlow : (∫ u in S, f u ∂σ) = w := by
    rw [← integral_indicator hS]
    have he : S.indicator f = fun u => v-min (g u) v := by
      funext u
      by_cases hu : u ∈ S
      · rw [indicator_of_mem hu,min_eq_left hu]
      · have hu' : v ≤ g u := le_of_not_ge hu
        rw [indicator_of_notMem hu,min_eq_right hu',sub_self]
    rw [he,integral_sub (integrable_const v) hmI,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,w]
  have htotal : (∫ u, f u ∂σ) = 0 := by
    unfold f
    rw [integral_sub (integrable_const v) hgI,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,v,sub_self]
  have hhigh : (∫ u in Sᶜ, f u ∂σ) = -w := by
    have h := integral_add_compl hS hfI
    rw [hlow,htotal] at h
    linarith
  have hpw : w ≤ v*p := by
    rw [← hlow]
    have h := integral_mono_ae hfI.integrableOn (integrable_const v)
      (μ:=σ.restrict S) (Filter.Eventually.of_forall fun u => show f u ≤ v from sub_le_self _ (hb u).1)
    rw [setIntegral_const,smul_eq_mul] at h
    change _ ≤ v*p
    linarith only [h]
  let L := ∫ u in S, f u^2 ∂σ
  let H := ∫ u in Sᶜ, f u^2 ∂σ
  have hL0 : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hH0 : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hL := setIntegral_square_cross_lower σ S hS f hfI.integrableOn hf2I.integrableOn
  have hH := setIntegral_square_cross_lower σ Sᶜ hS.compl f hfI.integrableOn hf2I.integrableOn
  rw [hlow] at hL
  rw [hhigh] at hH
  change w^2 ≤ p*L at hL
  change (-w)^2 ≤ q*H at hH
  have hsum : w^2 ≤ p*q*(L+H) := by
    nlinarith only [mul_le_mul_of_nonneg_left hL hq0,
      mul_le_mul_of_nonneg_left hH hp0, congrArg (fun z : ℝ => z*w^2) hpq]
  have hS2 : L+H = (∫ u, g u^2 ∂σ)-v^2 := by
    change (∫ u in S, f u^2 ∂σ)+(∫ u in Sᶜ, f u^2 ∂σ) = _
    rw [integral_add_compl hS hf2I]
    have heq : (fun u => f u^2) = fun u => g u^2 - (2*v)*g u + v^2 := by
      funext u
      unfold f
      ring
    rw [heq]
    change (∫ u, ((fun u => g u^2) - fun u => (2*v)*g u) u + v^2 ∂σ) = _
    rw [integral_add (hg2I.sub (hgI.const_mul (2*v))) (integrable_const (v^2))]
    change (∫ u, g u^2 - (2*v)*g u ∂σ) + (∫ _ : A, v^2 ∂σ) = _
    rw [integral_sub hg2I (hgI.const_mul (2*v)), integral_const_mul, integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change (∫ u, g u^2 ∂σ) - (2*v)*v + v^2 = _
    ring
  have hpw' : 0 ≤ v*p-w := sub_nonneg.mpr hpw
  have hbin : p*q*v^2 ≤ w*(v-w) := by
    have hh : 0 ≤ v*p+w-v := by linarith
    have hprod := mul_nonneg hpw' hh
    nlinarith only [hprod, congrArg (fun z : ℝ => z*p*v^2) hpq]
  have ht := mul_le_mul_of_nonneg_left hsum (sq_nonneg v)
  have hu := mul_le_mul_of_nonneg_right hbin (add_nonneg hL0 hH0)
  have hh : w^2*v^2 ≤ w*(v-w)*(L+H) := by nlinarith only [ht,hu]
  apply (mul_le_mul_iff_left₀ hw).mp
  rw [← hS2]
  nlinarith only [hh]

#print axioms setIntegral_square_cross_lower
#print axioms bounded_square_moment_missing_upper_half
end ConvexDistancePolar
