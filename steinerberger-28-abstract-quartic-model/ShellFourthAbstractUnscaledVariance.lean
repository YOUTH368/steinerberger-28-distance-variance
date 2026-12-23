/- SPDX-License-Identifier: MIT -/
import ShellFourthAbstractVariance
import ShellFourthRadiusBoundGeneric
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set
namespace ShellVarianceFourth

/-- Radius rescaling of the full abstract fourth-order variance expansion.
The parameter A is the logarithm of the outer volume. Geometric identity
with the actual shell variance is a separate theorem. -/
theorem abstract_unscaled_variance_fourth
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : ℝ→ℝ) {d A U : ℝ} (hd : 0<d) (hd1 : 1≤d)
    (hA : 0≤A) (hAU : A≤U) (hsmall : 2*(1/d)*U≤1)
    (hs : ∀ᵐ x ∂μ, |x|≤1) (hn : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (h₂ : ∫ x,x^2 ∂μ=1/d)
    (h₄ : ∫ x,x^4 ∂μ=3/(d*(d+2)))
    (h₆ : ∫ x,x^6 ∂μ=15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x,x^8 ∂μ=105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x,x^10 ∂μ=945/(d*(d+2)*(d+4)*(d+6)*(d+8)))
    (hLm : Measurable L) (hL : ∀ᵐ x ∂ν, 0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) ν)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂ν)≤(k.factorial:ℝ))
    (hF : Integrable (fun p : ℝ×ℝ=>abstractKernel μ ((1/d)*L p.1) ((1/d)*L p.2)) (ν.prod ν)) :
    let t := 1/d
    let j := fun k : ℕ=>∫ x,L x^k ∂ν
    let M := ∫ p : ℝ×ℝ,abstractKernel μ (t*L p.1) (t*L p.2) ∂ν.prod ν
    let S := ∫ x,Real.exp (-(2*(t*L x))) ∂ν
    let K := 44*(1160*1631+132)^2+48*U^4+U+100
    |Real.exp (2*t*A)*(2*S-2*M^2)-
      (t/2+(variance2 (j 1) (j 2)+A)*t^2+
        (variance3 (j 1) (j 2) (j 3)+2*A*variance2 (j 1) (j 2)+A^2)*t^3+
        unscaled4 (j 1) (j 2) (j 3) (j 4) A*t^4)|≤20*K^4*t^5 := by
  dsimp only
  let t := 1/d
  let j (k : ℕ) := ∫ x,L x^k ∂ν
  let M := ∫ p : ℝ×ℝ,abstractKernel μ (t*L p.1) (t*L p.2) ∂ν.prod ν
  let S := ∫ x,Real.exp (-(2*(t*L x))) ∂ν
  let C2 := variance2 (j 1) (j 2)
  let C3 := variance3 (j 1) (j 2) (j 3)
  let C4 := variance4 (j 1) (j 2) (j 3) (j 4)
  let K0 : ℝ := 1160*1631+132
  let K := 44*K0^2+48*U^4+U+100
  have ht : 0≤t := by positivity
  have ht1 : t≤1 := (div_le_one hd).mpr hd1
  have hU := hA.trans hAU
  have hj0 (k : ℕ) : 0≤j k := integral_nonneg_of_ae (hL.mono fun x hx=>pow_nonneg hx _)
  have hj1 : 0≤j 1 ∧ j 1≤1 := ⟨hj0 _,by simpa only [Nat.factorial_one,Nat.cast_one] using hJ 1⟩
  have hj2 : 0≤j 2 ∧ j 2≤2 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 2⟩
  have hj3 : 0≤j 3 ∧ j 3≤6 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 3⟩
  have hj4 : 0≤j 4 ∧ j 4≤24 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 4⟩
  obtain ⟨_,_,_,_,hC2,hC3,hC4⟩ := fourth_coefficient_bounds hj1 hj2 hj3 hj4
  have hV := abstract_normalized_variance_fourth μ ν L hd hd1 hs hn h₂ h₄ h₆ h₈ h₁₀ hLm hL hI hJ hF
  have hKB : 44*K0^2≤K := by dsimp [K]; linarith [show 0≤48*U^4 by positivity]
  have hKexp : 48*U^4≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity]
  have hKU : U≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity,show 0≤48*U^4 by positivity]
  have hK100 : 100≤K := by dsimp [K]; linarith [show 0≤44*K0^2 by positivity,show 0≤48*U^4 by positivity]
  have hV' : |2*S-2*M^2-(t/2+C2*t^2+C3*t^3+C4*t^4)|≤K*t^5 :=
    hV.trans (mul_le_mul_of_nonneg_right hKB (pow_nonneg ht 5))
  obtain ⟨hExp,hExp4⟩ := radius_squared_fourth_bound ht hA hAU hsmall
  have h := unscaled_variance_fourth_remainder ht ht1 (show 1≤K by linarith)
    (show |A|≤K by rw [abs_of_nonneg hA]; exact hAU.trans hKU)
    (hC2.trans hK100) (hC3.trans hK100) (hC4.trans hK100) (hExp.trans (by linarith only [hK100]))
    (hExp4.trans (mul_le_mul_of_nonneg_right hKexp (pow_nonneg ht 4))) hV'
  exact h

#print axioms abstract_unscaled_variance_fourth
end ShellVarianceFourth
