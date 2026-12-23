/- SPDX-License-Identifier: MIT -/
import ShellFourthAbstractMeanRefined
import ShellFourthVarianceErrorTransfer
import ShellFourthCoefficientBounds
import ExpNegQuarticIntegral
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set
namespace ShellVarianceFourth

/-- Fourth-order exponential moment estimate under any probability law
with nonnegative logarithmic variable and factorial moment bounds. -/
theorem abstract_second_fourth (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (L : ℝ→ℝ) (hLm : Measurable L) (hL : ∀ᵐ x ∂ν,0≤L x)
    (hI : ∀ k : ℕ, Integrable (fun x=>L x^k) ν)
    (hJ : ∀ k : ℕ, (∫ x,L x^k ∂ν)≤(k.factorial:ℝ))
    {t : ℝ} (ht : 0≤t) :
    let j := fun k : ℕ=>∫ x,L x^k ∂ν
    |(∫ x,Real.exp (-(2*(t*L x))) ∂ν)-
     (1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3+(2/3)*t^4*j 4)|≤32*t^5 := by
  dsimp only
  let F (x : ℝ) := Real.exp (-(2*(t*L x)))
  let P (x : ℝ) := 1-2*t*L x^1+2*t^2*L x^2-(4/3)*t^3*L x^3+(2/3)*t^4*L x^4
  let E (x : ℝ) := (32/120)*t^5*L x^5
  have hF : Integrable F ν := by
    apply (integrable_const (1:ℝ)).mono' (by unfold F; fun_prop)
    filter_upwards [hL] with x hx
    rw [Real.norm_of_nonneg (show 0≤F x by dsimp [F]; positivity)]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ht hx])
  have h0 : Integrable (fun _ : ℝ=>(1:ℝ)) ν := integrable_const _
  have h1 := (hI 1).const_mul (2*t)
  have h2 := (hI 2).const_mul (2*t^2)
  have h3 := (hI 3).const_mul ((4/3)*t^3)
  have h4 := (hI 4).const_mul ((2/3)*t^4)
  have hP : Integrable P ν := ((((h0.sub h1).add h2).sub h3).add h4)
  have hE : Integrable E ν := (hI 5).const_mul _
  have hPt : ∀ᵐ x ∂ν, ‖F x-P x‖≤E x := by
    filter_upwards [hL] with x hx
    have h := VarianceRadialError.exp_neg_quartic_taylor_global (x:=2*(t*L x)) (by positivity)
    rw [Real.norm_eq_abs]
    have he : P x=1-2*(t*L x)+(2*(t*L x))^2/2-(2*(t*L x))^3/6+(2*(t*L x))^4/24 := by
      dsimp [P]
      ring
    rw [he,abs_sub_comm,abs_of_nonneg h.1]
    exact h.2.trans_eq (by dsimp [E]; ring)
  have h := norm_integral_le_of_norm_le hE hPt
  rw [integral_sub hF hP,Real.norm_eq_abs] at h
  have hEval : (∫ x,E x ∂ν)≤32*t^5 := by
    unfold E
    rw [integral_const_mul]
    have hJ5 := hJ 5
    norm_num [Nat.factorial] at hJ5
    exact (mul_le_mul_of_nonneg_left hJ5 (by positivity : 0≤(32/120:ℝ)*t^5)).trans_eq (by ring)
  have hPval : (∫ x,P x ∂ν)=
      1-2*t*(∫ x,L x^1 ∂ν)+2*t^2*(∫ x,L x^2 ∂ν)-
      (4/3)*t^3*(∫ x,L x^3 ∂ν)+(2/3)*t^4*(∫ x,L x^4 ∂ν) := by
    unfold P
    erw [integral_add (((h0.sub h1).add h2).sub h3) h4,
      integral_sub ((h0.sub h1).add h2) h3,integral_add (h0.sub h1) h2,
      integral_sub h0 h1,integral_const,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul]
    simp [Measure.real]
    exact integral_const_mul ((2/3)*t^4) (fun x=>L x^4)
  have hh := h.trans hEval
  rw [hPval] at hh
  exact hh

/-- Full normalized fourth variance of the abstract angular-radial model.
Actual geometric identification is a separate theorem. -/
theorem abstract_normalized_variance_fourth
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : ℝ→ℝ) {d : ℝ} (hd : 0<d) (hd1 : 1≤d)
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
    let K : ℝ := 1160*1631+132
    |2*S-2*M^2-(t/2+variance2 (j 1) (j 2)*t^2+
      variance3 (j 1) (j 2) (j 3)*t^3+
      variance4 (j 1) (j 2) (j 3) (j 4)*t^4)|≤44*K^2*t^5 := by
  dsimp only
  let t := 1/d
  let j (k : ℕ) := ∫ x,L x^k ∂ν
  let M := ∫ p : ℝ×ℝ,abstractKernel μ (t*L p.1) (t*L p.2) ∂ν.prod ν
  let S := ∫ x,Real.exp (-(2*(t*L x))) ∂ν
  let a := mean1 (j 1)
  let b := mean2 (j 1) (j 2)
  let c := mean3 (j 1) (j 2) (j 3)
  let e := mean4 (j 1) (j 2) (j 3) (j 4)
  let K : ℝ := 1160*1631+132
  have ht : 0≤t := by positivity
  have ht1 : t≤1 := by exact (div_le_one hd).mpr hd1
  have hj0 (k : ℕ) : 0≤j k := integral_nonneg_of_ae (hL.mono fun x hx=>pow_nonneg hx _)
  have hj1 : 0≤j 1 ∧ j 1≤1 := ⟨hj0 _,by simpa only [Nat.factorial_one,Nat.cast_one] using hJ 1⟩
  have hj2 : 0≤j 2 ∧ j 2≤2 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 2⟩
  have hj3 : 0≤j 3 ∧ j 3≤6 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 3⟩
  have hj4 : 0≤j 4 ∧ j 4≤24 := ⟨hj0 _,by simpa [Nat.factorial_succ] using hJ 4⟩
  obtain ⟨ha,hb,hc,he,_,_,_⟩ := fourth_coefficient_bounds hj1 hj2 hj3 hj4
  have hM := abstract_normalized_mean_fourth μ ν L hd hd1 hs hn h₂ h₄ h₆ h₈ h₁₀ hL hI hJ hF
  have hM' : |M-(1+a*t+b*t^2+c*t^3+e*t^4)|≤K*t^5 := by
    rw [show 1+a*t+b*t^2+c*t^3+e*t^4=1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024)+
      t^4*mean4 (j 1) (j 2) (j 3) (j 4) by unfold a b c e mean1 mean2 mean3; ring]
    exact hM.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg ht 5))
  have hS := abstract_second_fourth ν L hLm hL hI hJ ht
  have hS' : |S-(1+(-2*j 1)*t+(2*j 2)*t^2+(-4*j 3/3)*t^3+(2*j 4/3)*t^4)|≤K*t^5 := by
    rw [show 1+(-2*j 1)*t+(2*j 2)*t^2+(-4*j 3/3)*t^3+(2*j 4/3)*t^4=
      1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3+(2/3)*t^4*j 4 by ring]
    exact hS.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; norm_num) (pow_nonneg ht 5))
  have hK : 1≤K := by dsimp [K]; norm_num
  have hK100 : 100≤K := by dsimp [K]; norm_num
  have h := normalized_variance_fourth_remainder ht ht1 hK
    (ha.trans hK100) (hb.trans hK100) (hc.trans hK100) (he.trans hK100) hM' hS'
  have hc1 : 2*(-2*j 1-2*a)=1/2 := by unfold a mean1; ring
  have hc2 : 2*(2*j 2-2*b-a^2)=variance2 (j 1) (j 2) := by unfold a b mean1 mean2 variance2; ring
  have hc3 : 2*(-4*j 3/3-2*c-2*a*b)=variance3 (j 1) (j 2) (j 3) := by unfold a b c mean1 mean2 mean3 variance3; ring
  have hc4 : 2*(2*j 4/3-2*e-2*a*c-b^2)=variance4 (j 1) (j 2) (j 3) (j 4) :=
    variance_fourth_coeff_identity (j 1) (j 2) (j 3) (j 4)
  rw [hc1,hc2,hc3,hc4] at h
  rw [show (1/2:ℝ)*t+variance2 (j 1) (j 2)*t^2+
      variance3 (j 1) (j 2) (j 3)*t^3+variance4 (j 1) (j 2) (j 3) (j 4)*t^4=
    t/2+variance2 (j 1) (j 2)*t^2+
      variance3 (j 1) (j 2) (j 3)*t^3+variance4 (j 1) (j 2) (j 3) (j 4)*t^4 by ring] at h
  exact h

#print axioms abstract_second_fourth
#print axioms abstract_normalized_variance_fourth
end ShellVarianceFourth
