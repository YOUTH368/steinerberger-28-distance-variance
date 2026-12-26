/- SPDX-License-Identifier: MIT -/
import ThinEvenRational
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option warningAsError true
noncomputable section

namespace VarianceShellSeries

def thinEvenCutoffR (d : ℕ) : ℝ := (thinEvenCutoffNumerator d : ℝ)/1000

theorem thinEvenCutoff_cast (d : ℕ) : (thinEvenCutoffQ d : ℝ) = thinEvenCutoffR d := by
  norm_num [thinEvenCutoffQ, thinEvenCutoffR]

/-- Exact real-number form of the finite rational endpoint certificate. -/
theorem thinEven_real_certificate {d : ℕ} (hlo : 6 ≤ d) (hhi : d ≤ 32)
    (he : Even d) :
    let c := thinEvenCutoffR d
    let δ := (1-c)/(1+c)
    0 < c ∧ c < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < 1-c^d ∧
      (1+δ^2)*(1-(((1-δ^2)/(1+δ^2))^2/(8*(d:ℝ))))^2 *
        (1+δ*(1+c^d)/(1-c^d))/(1+1/(d:ℝ)) < 1 := by
  obtain ⟨k,hk⟩ := he
  have h3 : 3 ≤ k := by omega
  have h16 : k ≤ 16 := by omega
  have hd : d = 2*k := by omega
  rw [hd]
  dsimp only
  interval_cases k <;> norm_num [thinEvenCutoffR,thinEvenCutoffNumerator]

/-- For d≥1 and 0≤x≤y≤1, the angular factor in the thin-window
certificate is increasing. This is elementary scalar arithmetic, not the
actual expectation comparison. -/
theorem thinEven_angular_factor_mono {d x y : ℝ} (hd : 1 ≤ d)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (1+x^2)*(1-(((1-x^2)/(1+x^2))^2/(8*d)))^2 ≤
      (1+y^2)*(1-(((1-y^2)/(1+y^2))^2/(8*d)))^2 := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have hx1 : x ≤ 1 := hxy.trans hy
  have hsq : x^2 ≤ y^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x+y by positivity)]
  have hxp : 0 < 1+x^2 := by positivity
  have hyp : 0 < 1+y^2 := by positivity
  let a := (1-x^2)/(1+x^2)
  let b := (1-y^2)/(1+y^2)
  have ha0 : 0 ≤ a := div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+x by positivity)]) hxp.le
  have hb0 : 0 ≤ b := div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+y by positivity)]) hyp.le
  have hab : b ≤ a := by
    dsimp only [a,b]
    apply (div_le_div_iff₀ hyp hxp).mpr
    nlinarith [hsq]
  have ha1 : a ≤ 1 := (div_le_one hxp).mpr (by nlinarith)
  have hsq' : b^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b by positivity)]
  have ha1sq : a^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1+a by positivity)]
  have hd8 : 0 < 8*d := by positivity
  have hdiv : b^2/(8*d) ≤ a^2/(8*d) := div_le_div_of_nonneg_right hsq' hd8.le
  have hnon : 0 ≤ 1-a^2/(8*d) := by
    have h := (div_le_one hd8).mpr (show a^2 ≤ 8*d by linarith)
    linarith
  have horder : 1-a^2/(8*d) ≤ 1-b^2/(8*d) := by linarith
  have hnon' := hnon.trans horder
  have hsq'' : (1-a^2/(8*d))^2 ≤ (1-b^2/(8*d))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr horder) (show 0 ≤ (1-a^2/(8*d))+(1-b^2/(8*d)) by positivity)]
  exact mul_le_mul (by linarith) hsq'' (sq_nonneg _) (by positivity)

#print axioms thinEvenCutoff_cast
#print axioms thinEven_real_certificate
#print axioms thinEven_angular_factor_mono
end VarianceShellSeries
