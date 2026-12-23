/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar

theorem setIntegral_rpow_jensen {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsFiniteMeasure σ] (S : Set A) (_hS : MeasurableSet S)
    {k : ℝ} (f : A → ℝ) (hf0 : ∀ u, 0 ≤ f u)
    (hf : IntegrableOn f S σ) (hfk : IntegrableOn (fun u => f u ^ k) S σ)
    (hk : 1 ≤ k) (hs : 0 < σ.real S) :
    σ.real S * ((∫ u in S, f u ∂σ)/σ.real S)^k ≤
       ∫ u in S, f u^k ∂σ := by
  have h0 : σ S ≠ 0 := by intro h; simp [Measure.real,h] at hs
  let μ := (σ S)⁻¹ • σ.restrict S
  let _ : IsProbabilityMeasure μ := ⟨by
      rw [show μ univ = (σ S)⁻¹ * σ S by
          simp [μ, Measure.smul_apply, smul_eq_mul],
          ENNReal.inv_mul_cancel h0 (measure_ne_top σ S)]⟩
  have hfi : Integrable f μ := hf.smul_measure (ENNReal.inv_ne_top.mpr h0)
  have hfki : Integrable (fun u => f u^k) μ := hfk.smul_measure (ENNReal.inv_ne_top.mpr h0)
  have hJ := (convexOn_rpow hk).map_integral_le
    (Real.continuous_rpow_const (by linarith : 0 ≤ k)).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun u => show f u ∈ Ici 0 from hf0 u) hfi hfki
  change (∫ u, f u ∂μ)^k ≤ ∫ u, f u^k ∂μ at hJ
  unfold μ at hJ
  simp_rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hJ
  change ((σ.real S)⁻¹*(∫ u in S, f u ∂σ))^k ≤
    (σ.real S)⁻¹*(∫ u in S, f u^k ∂σ) at hJ
  rw [← div_eq_inv_mul] at hJ
  have h := (le_div_iff₀ hs).mp (by simpa only [← div_eq_inv_mul] using hJ)
  simpa only [mul_comm] using h

/-- Exact two-bin Jensen lower bound for a bounded nonnegative angular
volume coordinate. Here v is the mean and w is its below-mean deficit. -/
theorem bounded_rpow_moment_missing_two_bin {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (g : A → ℝ)
    (hg : Measurable g) (hb : ∀ u, g u ∈ Icc 0 1)
    (k : ℝ) (hk : 1 ≤ k) :
    let v := ∫ u, g u ∂σ
    let w := v - ∫ u, min (g u) v ∂σ
    let p := σ.real {u | g u ≤ v}
    0 < v → 0 < w →
      0 < p ∧ p < 1 ∧ w/v ≤ p ∧
        p * (v-w/p)^k + (1-p)*(v+w/(1-p))^k ≤ ∫ u, g u^k ∂σ := by
  dsimp only
  let v := ∫ u, g u ∂σ
  let w := v - ∫ u, min (g u) v ∂σ
  intro hv hw
  have hgI : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hb u).1]; exact (hb u).2)
  have hv1 : v ≤ 1 := by
    have h := integral_mono hgI (integrable_const (1:ℝ)) fun x => (hb x).2
    simpa [v] using h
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

  have hp : 0 < p := by
    by_contra! hh
    have he : p=0 := le_antisymm hh hp0
    rw [he,mul_zero] at hpw
    linarith
  have hq : 0 < q := by
    by_contra! hh
    have he : q=0 := le_antisymm hh hq0
    have hz : σ Sᶜ = 0 := by
      by_contra! hn
      have hpos := ENNReal.toReal_pos hn (measure_ne_top σ Sᶜ)
      change q=0 at he
      change 0 < q at hpos
      linarith
    rw [show σ.restrict Sᶜ = 0 from Measure.restrict_eq_zero.mpr hz,integral_zero_measure] at hhigh
    linarith
  have hgkI : Integrable (fun u => g u^k) σ := Integrable.of_bound
    ((Real.continuous_rpow_const (by linarith : 0 ≤ k)).measurable.comp hg).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb u).1 _)]
      exact Real.rpow_le_one (hb u).1 (hb u).2 (by linarith))
  have hGL : (∫ u in S, g u ∂σ) = v*p-w := by
    unfold f at hlow
    rw [integral_sub (integrable_const v) hgI.integrableOn,setIntegral_const,smul_eq_mul] at hlow
    change p*v - _ = w at hlow
    linarith
  have hGH : (∫ u in Sᶜ, g u ∂σ) = v*q+w := by
    unfold f at hhigh
    rw [integral_sub (integrable_const v) hgI.integrableOn,setIntegral_const,smul_eq_mul] at hhigh
    change q*v - _ = -w at hhigh
    linarith
  have hL := setIntegral_rpow_jensen σ S hS g (fun u => (hb u).1)
    hgI.integrableOn hgkI.integrableOn hk hp
  have hH := setIntegral_rpow_jensen σ Sᶜ hS.compl g (fun u => (hb u).1)
    hgI.integrableOn hgkI.integrableOn hk hq
  rw [hGL] at hL
  rw [hGH] at hH
  have hl : (v*p-w)/p=v-w/p := by field_simp [hp.ne']
  have hh : (v*q+w)/q=v+w/q := by field_simp [hq.ne']
  rw [hl] at hL
  rw [hh] at hH
  have hs := add_le_add hL hH
  rw [integral_add_compl hS hgkI] at hs
  refine ⟨hp,by linarith,(div_le_iff₀ hv).mpr (by linarith),?_⟩
  have he : 1-p=q := by linarith
  rw [he]
  exact hs

#print axioms setIntegral_rpow_jensen
#print axioms bounded_rpow_moment_missing_two_bin
end ConvexDistancePolar
