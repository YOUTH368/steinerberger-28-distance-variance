/- SPDX-License-Identifier: MIT -/
import ThinRadialMonotone
import ThinEvenScalarBound

set_option warningAsError true
noncomputable section

namespace VarianceShellSeries

/-- The exact thin-window scalar product bound on the entire high-ratio
interval in every even dimension six through thirty-two. No radial comparison
hypothesis remains; this theorem is scalar only, not actual stationarity. -/
theorem thinEven_scalar_bound_unconditional {d : ℕ}
    (hlo : 6 ≤ d) (hhi : d ≤ 32) (he : Even d)
    {t : ℝ} (hct : thinEvenCutoffR d ≤ t) (ht : t < 1) :
    thinEvenAngularFactor (d:ℝ) (thinEvenDeltaR t) * thinEvenRadialFactor d t < 1 := by
  obtain ⟨hc0,_,_,_,_,_⟩ := thinEven_real_certificate hlo hhi he
  have hd : 0 < d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := VarianceRadialMonotonic.radial_factor_antitone hd hc0 hct ht
  apply thinEven_scalar_bound hlo hhi he hct ht
  unfold thinEvenRadialFactor thinEvenDeltaR
  have h' : (1-t)/(1+t)*(1+t^d)/(1-t^d) ≤
      (1-thinEvenCutoffR d)/(1+thinEvenCutoffR d)*(1+thinEvenCutoffR d^d)/(1-thinEvenCutoffR d^d) := by
    simpa only [mul_div_assoc] using h
  exact div_le_div_of_nonneg_right (add_le_add_right h' 1) (by positivity)

#print axioms thinEven_scalar_bound_unconditional
end VarianceShellSeries
