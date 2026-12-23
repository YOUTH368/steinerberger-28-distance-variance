/- SPDX-License-Identifier: MIT -/
import AngularCubic
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory
namespace ShellAngularDecic

private theorem yPowers {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    y^6 ≤ y^5 ∧ y^7 ≤ y^5 ∧ y^8 ≤ y^5 := by
  exact ⟨pow_le_pow_of_le_one h0 h1 (by decide),
    pow_le_pow_of_le_one h0 h1 (by decide),pow_le_pow_of_le_one h0 h1 (by decide)⟩

private theorem innerQuintic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    let P := 1-y/2-y^2/8-y^3/16-5*y^4/128
    0 ≤ P-Real.sqrt (1-y) ∧ P-Real.sqrt (1-y) ≤ (35/128)*y^5 := by
  dsimp only
  let P := 1-y/2-y^2/8-y^3/16-5*y^4/128
  let s := Real.sqrt (1-y)
  change 0 ≤ P-s ∧ P-s ≤ (35/128)*y^5
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hy4 : y^4 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 4
  have hp : 35/128 ≤ P := by dsimp [P]; linarith
  have hs := Real.sqrt_nonneg (1-y)
  have hs2 : s^2=1-y := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hidentity : P^2-s^2=7*y^5/128+7*y^6/512+5*y^7/1024+25*y^8/16384 := by rw [hs2]; dsimp [P]; ring
  have hsq : 0 ≤ P^2-s^2 := by rw [hidentity]; positivity
  have hsP : s ≤ P := (sq_le_sq₀ hs (by linarith)).mp (by linarith)
  obtain ⟨h6,h7,h8⟩ := yPowers h0 h1
  have hsqUpper : P^2-s^2 ≤ 1225/16384*y^5 := by rw [hidentity]; linarith only [h6,h7,h8]
  have hmul : (P-s)*(35/128) ≤ (P-s)*(P+s) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsP)
  constructor
  · exact sub_nonneg.mpr hsP
  · nlinarith only [hmul,hsqUpper]

/-- Tenth-order error for the symmetric square root after the eighth-power
Taylor term, valid on the entire closed support [-1,1]. -/
theorem symmetric_sqrt_decic {x : ℝ} (hx : |x| ≤ 1) :
    let p := 1-x^2/8-5*x^4/128-21*x^6/1024-429*x^8/32768
    let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
    0 ≤ p-S ∧ p-S ≤ (1/4)*x^10 := by
  dsimp only
  let y := x^2
  let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
  let p := 1-y/8-5*y^2/128-21*y^3/1024-429*y^4/32768
  let P := 1-y/2-y^2/8-y^3/16-5*y^4/128
  let s := Real.sqrt (1-y)
  rw [show x^4=y^2 by dsimp [y]; ring,show x^6=y^3 by dsimp [y]; ring,
    show x^8=y^4 by dsimp [y]; ring,show x^10=y^5 by dsimp [y]; ring]
  change 0 ≤ p-S ∧ p-S ≤ (1/4)*y^5
  have h0 : 0 ≤ y := sq_nonneg _
  have h1 : y ≤ 1 := by simpa [y,sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hy4 : y^4 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 4
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hp : (4:ℝ)/5 ≤ p := by dsimp [p]; linarith
  have hra : 0 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hrb : 0 ≤ 1-x := by linarith [(abs_le.mp hx).2]
  have hSsq : S^2=(1+s)/2 := by
    have hh : Real.sqrt (1+x)*Real.sqrt (1-x)=s := by
      rw [← Real.sqrt_mul hra]
      dsimp [s,y]
      congr 1
      ring
    dsimp [S]
    nlinarith only [Real.sq_sqrt hra, Real.sq_sqrt hrb, hh]
  have hP : 0 ≤ P-s ∧ P-s ≤ (35/128)*y^5 := innerQuintic h0 h1
  have hrem : p^2-(1+P)/2=639*y^5/131072+3027*y^6/2097152+
      9009*y^7/16777216+184041*y^8/1073741824 := by
    dsimp [p,P]
    ring
  have hrem0 : 0 ≤ p^2-(1+P)/2 := by rw [hrem]; positivity
  have hrem1 : p^2-(1+P)/2 ≤ (1/100)*y^5 := by
    rw [hrem]
    obtain ⟨h6,h7,h8⟩ := yPowers h0 h1
    linarith only [h6,h7,h8,pow_nonneg h0 5]
  have hSp : S ≤ p := (sq_le_sq₀ hs (by linarith)).mp (by rw [hSsq]; linarith [hP.1])
  have hmul : (p-S)*(4/5) ≤ (p-S)*(p+S) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hSp)
  have hdiff : p^2-S^2 ≤ (1/5)*y^5 := by
    rw [hSsq]
    linarith only [hrem1,hP.2,pow_nonneg h0 5]
  exact ⟨sub_nonneg.mpr hSp, by nlinarith only [hmul,hdiff]⟩

#print axioms symmetric_sqrt_decic
end ShellAngularDecic

namespace VarianceAngularCubic
theorem angular_quartic_remainder_of_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hB : |B|  ≤  1) (hs : ∀ᵐ x ∂μ, |x|  ≤  1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x, x^8 ∂μ = 105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x, x^10 ∂μ = 945/(d*(d+2)*(d+4)*(d+6)*(d+8))) :
    let m := ∫ x, Real.sqrt (1-B*x) ∂μ
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))-45045*B^8/(32768*(d*(d+2)*(d+4)*(d+6)))
    0  ≤  p-m ∧ p-m  ≤  945*B^10/(4*(d*(d+2)*(d+4)*(d+6)*(d+8))) := by
  dsimp only
  rw [angular_mean_eq_symSqrt μ hB hs hn]
  have hbx : ∀ᵐ x ∂μ, |B*x|  ≤  1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have hi : Integrable (fun x => symSqrt (B*x)) μ := by
    apply (integrable_const (Real.sqrt 2)).mono' (by unfold symSqrt; fun_prop)
    filter_upwards [hbx] with x hx
    have h₁ := Real.sqrt_le_sqrt (show 1+B*x  ≤  2 by linarith [(abs_le.mp hx).2])
    have h₂' := Real.sqrt_le_sqrt (show 1-B*x  ≤  2 by linarith [(abs_le.mp hx).1])
    rw [Real.norm_of_nonneg (by unfold symSqrt; positivity)]
    unfold symSqrt
    linarith
  have hp (k : ℕ) : Integrable (fun x : ℝ => x^k) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg x) hx k
  let p := fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6-(429*B^8/32768)*x^8
  have ip₂ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2) μ :=
    (integrable_const (1:ℝ)).sub ((hp 2).const_mul _)
  have ip₄ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4) μ :=
    ip₂.sub ((hp 4).const_mul _)
  have ip₆ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6) μ :=
    ip₄.sub ((hp 6).const_mul _)
  have ip : Integrable p μ := ip₆.sub ((hp 8).const_mul _)
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hpval : (∫ x, p x ∂μ) =
      1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))-45045*B^8/(32768*(d*(d+2)*(d+4)*(d+6))) := by
    dsimp [p]
    rw [integral_sub ip₆ ((hp 8).const_mul (429*B^8/32768)),
      integral_sub ip₄ ((hp 6).const_mul (21*B^6/1024)),
      integral_sub ip₂ ((hp 4).const_mul (5*B^4/128)),
      integral_sub (integrable_const (1:ℝ)) ((hp 2).const_mul (B^2/8))]
    simp only [integral_const, hμ, one_smul, integral_const_mul, h₂, h₄, h₆, h₈]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hpval, ← integral_sub ip hi]
  have hae : ∀ᵐ x ∂μ,
      0  ≤  p x-symSqrt (B*x) ∧ p x-symSqrt (B*x)  ≤  (B^10/4)*x^10 := by
    filter_upwards [hbx] with x hx
    have hh := ShellAngularDecic.symmetric_sqrt_decic hx
    change 0  ≤  1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768-symSqrt (B*x) ∧
      1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768-symSqrt (B*x)  ≤  (1/4 : ℝ)*(B*x)^10 at hh
    rw [show 1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768 = p x by dsimp [p]; ring,
      show (1/4 : ℝ)*(B*x)^10 = (B^10/4)*x^10 by ring] at hh
    exact hh
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ hx => hx.1), ?_⟩
  calc
    _  ≤  ∫ x, (B^10/4)*x^10 ∂μ :=
      integral_mono_ae (ip.sub hi) ((hp 10).const_mul _) (hae.mono fun _ hx => hx.2)
    _ = _ := by rw [integral_const_mul,h₁₀]; simp only [div_eq_mul_inv,mul_inv_rev]; ring


#print axioms angular_quartic_remainder_of_moments
end VarianceAngularCubic

