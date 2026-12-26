/- SPDX-License-Identifier: MIT -/
import ThinEvenRationalReal

set_option warningAsError true
noncomputable section

namespace VarianceShellSeries

def thinEvenDeltaR (t : ℝ) : ℝ := (1-t)/(1+t)

def thinEvenAngularFactor (d x : ℝ) : ℝ :=
  (1+x^2)*(1-(((1-x^2)/(1+x^2))^2/(8*d)))^2

def thinEvenRadialFactor (d : ℕ) (t : ℝ) : ℝ :=
  (1+thinEvenDeltaR t*(1+t^d)/(1-t^d))/(1+1/(d:ℝ))

/-- The angular relative-gap scalar decreases with the radius ratio. -/
theorem thinEven_delta_antitone {c t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (ht : t ≤ 1) :
    0 ≤ thinEvenDeltaR t ∧ thinEvenDeltaR t ≤ thinEvenDeltaR c := by
  have ht0 : 0 ≤ t := hc.trans hct
  have hcp : 0 < 1+c := by linarith
  have htp : 0 < 1+t := by linarith
  unfold thinEvenDeltaR
  constructor
  · exact div_nonneg (sub_nonneg.mpr ht) htp.le
  · apply (div_le_div_iff₀ htp hcp).mpr
    nlinarith

/-- The radial factor is nonnegative in the genuine ratio interval. -/
theorem thinEven_radial_factor_nonneg {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 ≤ thinEvenRadialFactor d t := by
  have hp : t^d < 1 := by
    simpa using pow_lt_pow_left₀ ht1 ht0 hd.ne'
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hδ : 0 ≤ thinEvenDeltaR t := by
    unfold thinEvenDeltaR
    exact div_nonneg (sub_nonneg.mpr ht1.le) (by positivity)
  unfold thinEvenRadialFactor
  have htPow : 0 ≤ t^d := pow_nonneg ht0 d
  have hq : 0 < 1-t^d := sub_pos.mpr hp
  positivity

/-- Conditional scalar bound throughout the high-ratio interval.
The only remaining scalar input is antitonicity of the radial factor
between the cutoff and the actual ratio. No geometric claim is made. -/
theorem thinEven_scalar_bound {d : ℕ} (hlo : 6 ≤ d) (hhi : d ≤ 32) (he : Even d)
    {t : ℝ} (hct : thinEvenCutoffR d ≤ t) (ht : t < 1)
    (hrad : thinEvenRadialFactor d t ≤ thinEvenRadialFactor d (thinEvenCutoffR d)) :
    thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR t) * thinEvenRadialFactor d t < 1 := by
  obtain ⟨hc0,hc1,hδ0,hδ1,hq,hprod⟩ := thinEven_real_certificate hlo hhi he
  let c := thinEvenCutoffR d
  have hd : 0 < d := by omega
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have ht0 : 0 ≤ t := hc0.le.trans hct
  have hδ := thinEven_delta_antitone hc0.le hct ht.le
  have hδc : thinEvenDeltaR c ≤ 1 := hδ1.le
  have hA : thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR t) ≤
      thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR c) :=
    thinEven_angular_factor_mono hdR hδ.1 hδ.2 hδc
  have hR0 := thinEven_radial_factor_nonneg hd ht0 ht
  have hA0 : 0 ≤ thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR c) := by
    unfold thinEvenAngularFactor
    positivity
  have hP : thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR c) * thinEvenRadialFactor d c < 1 :=
    by simpa only [thinEvenAngularFactor, thinEvenRadialFactor, thinEvenDeltaR, c,
      mul_div_assoc] using hprod
  exact ((mul_le_mul_of_nonneg_right hA hR0).trans
    (mul_le_mul_of_nonneg_left hrad hA0)).trans_lt hP

#print axioms thinEven_delta_antitone
#print axioms thinEven_radial_factor_nonneg
#print axioms thinEven_scalar_bound

end VarianceShellSeries
