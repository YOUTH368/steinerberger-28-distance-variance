/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open MeasureTheory
namespace ShellVarianceFourth

private theorem three_log_seventh_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x+y)^7 ≤ 2187*(1+x^7+y^7) := by
  let m := max (1:ℝ) (max x y)
  have h1 : 1 ≤ m := le_max_left _ _
  have h2 : x ≤ m := (le_max_left x y).trans (le_max_right _ _)
  have h3 : y ≤ m := (le_max_right x y).trans (le_max_right _ _)
  have hsum : 1+x+y ≤ 3*m := by linarith
  have hsum0 : 0 ≤ 1+x+y := by positivity
  have hp := pow_le_pow_left₀ hsum0 hsum 7
  have hm : m^7 ≤ 1+x^7+y^7 := by
    dsimp [m]
    rcases le_total x y with hxy|hyx
    · rw [max_eq_right hxy]
      rcases le_total (1:ℝ) y with h|h
      · rw [max_eq_right h]
        nlinarith only [pow_nonneg hx 7,pow_nonneg hy 7]
      · rw [max_eq_left h]
        nlinarith only [pow_nonneg hx 7,pow_nonneg hy 7]
    · rw [max_eq_left hyx]
      rcases le_total (1:ℝ) x with h|h
      · rw [max_eq_right h]
        nlinarith only [pow_nonneg hx 7,pow_nonneg hy 7]
      · rw [max_eq_left h]
        nlinarith only [pow_nonneg hx 7,pow_nonneg hy 7]
  nlinarith only [hp,hm]

/-- Uniform integration of an actual product-law residual dominated by a
seventh log power. The law is arbitrary, with a seventh-moment bound. -/
theorem generic_seventh_residual_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ → ℝ) (hL : ∀ᵐ x ∂μ, 0 ≤ L x)
    (hL7 : Integrable (fun x => L x^7) μ)
    (hJ : (∫ x,L x^7 ∂μ) ≤ 5040)
    (F T : ℝ×ℝ → ℝ) (hF : Integrable F (μ.prod μ)) (hT : Integrable T (μ.prod μ))
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hPt : ∀ᵐ p ∂μ.prod μ, |F p-T p| ≤ K*(1+L p.1+L p.2)^7*t^5) :
    |(∫ p,F p ∂μ.prod μ)-(∫ p,T p ∂μ.prod μ)| ≤ K*2187*10081*t^5 := by
  let E (p : ℝ×ℝ) := K*2187*t^5*(1+L p.1^7+L p.2^7)
  have hI1 : Integrable (fun p : ℝ×ℝ=>L p.1^7) (μ.prod μ) := by
    simpa only [smul_eq_mul,mul_one] using hL7.smul_prod (integrable_const (1:ℝ) (μ:=μ))
  have hI2 : Integrable (fun p : ℝ×ℝ=>L p.2^7) (μ.prod μ) := by
    simpa only [smul_eq_mul,one_mul] using (integrable_const (1:ℝ) (μ:=μ)).smul_prod hL7
  have hC : Integrable (fun _ : ℝ×ℝ=>(1:ℝ)) (μ.prod μ) := integrable_const _
  have hE : Integrable E (μ.prod μ) := ((hC.add hI1).add hI2).const_mul _
  have hL1 : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ, 0 ≤ L p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).tendsto_ae.eventually hL
  have hL2 : ∀ᵐ p : ℝ×ℝ ∂μ.prod μ, 0 ≤ L p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).tendsto_ae.eventually hL
  have hPt' : ∀ᵐ p ∂μ.prod μ, ‖F p-T p‖ ≤ E p := by
    filter_upwards [hL1,hL2,hPt] with p hp hq h
    rw [Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right (three_log_seventh_bound hp hq) (show 0 ≤ K*t^5 by positivity)
    exact h.trans (by dsimp [E]; nlinarith only [hh])
  have h := norm_integral_le_of_norm_le hE hPt'
  rw [integral_sub hF hT,Real.norm_eq_abs] at h
  have hI1val : (∫ p : ℝ×ℝ,L p.1^7 ∂μ.prod μ)=∫ v,L v^7 ∂μ := by
    simpa only [mul_one,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_prod_mul (μ:=μ) (ν:=μ) (fun v=>L v^7) (fun _=>(1:ℝ)))
  have hI2val : (∫ p : ℝ×ℝ,L p.2^7 ∂μ.prod μ)=∫ v,L v^7 ∂μ := by
    simpa only [one_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_prod_mul (μ:=μ) (ν:=μ) (fun _=>(1:ℝ)) (fun v=>L v^7))
  have hEval : (∫ p,E p ∂μ.prod μ) =
      K*2187*t^5*(1+(∫ v,L v^7 ∂μ)+(∫ v,L v^7 ∂μ)) := by
    unfold E
    rw [integral_const_mul]
    have hA : (∫ p : ℝ×ℝ,1+L p.1^7+L p.2^7 ∂μ.prod μ) =
        (∫ p : ℝ×ℝ,1+L p.1^7 ∂μ.prod μ)+(∫ p : ℝ×ℝ,L p.2^7 ∂μ.prod μ) := by
      simpa only [Pi.add_apply] using integral_add (hC.add hI1) hI2
    have hB : (∫ p : ℝ×ℝ,1+L p.1^7 ∂μ.prod μ) =
        (∫ _p : ℝ×ℝ,(1:ℝ) ∂μ.prod μ)+(∫ p : ℝ×ℝ,L p.1^7 ∂μ.prod μ) := by
      simpa only [Pi.add_apply] using integral_add hC hI1
    rw [hA,hB,integral_const,hI1val,hI2val]
    simp [Measure.real]
  rw [hEval] at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left (show 1+(∫ v,L v^7 ∂μ)+(∫ v,L v^7 ∂μ)≤10081 by linarith only [hJ])
      (show 0≤K*2187*t^5 by positivity)
    nlinarith only [hh])

#print axioms generic_seventh_residual_bound
end ShellVarianceFourth
