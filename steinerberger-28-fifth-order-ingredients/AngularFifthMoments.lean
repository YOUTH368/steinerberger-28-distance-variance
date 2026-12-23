/- SPDX-License-Identifier: MIT -/
import AngularCubic
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory
namespace ShellAngularDuodecic

private theorem innerSextic {y : ℝ} (h0 : 0≤y) (h1 : y≤1) :
    let P := 1-y/2-y^2/8-y^3/16-5*y^4/128-7*y^5/256
    0≤P-Real.sqrt (1-y) ∧ P-Real.sqrt (1-y)≤(63/256)*y^6 := by
  dsimp only
  let P := 1-y/2-y^2/8-y^3/16-5*y^4/128-7*y^5/256
  let s := Real.sqrt (1-y)
  change 0≤P-s ∧ P-s≤(63/256)*y^6
  have hy2 : y^2≤1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3≤1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hy4 : y^4≤1 := by simpa using pow_le_pow_left₀ h0 h1 4
  have hy5 : y^5≤1 := by simpa using pow_le_pow_left₀ h0 h1 5
  have hp : 63/256≤P := by dsimp [P]; linarith
  have hs := Real.sqrt_nonneg (1-y)
  have hs2 : s^2=1-y := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hid : P^2-s^2=21*y^6/512+3*y^7/256+81*y^8/16384+35*y^9/16384+49*y^10/65536 := by
    rw [hs2]; dsimp [P]; ring
  have hsq : 0≤P^2-s^2 := by rw [hid]; positivity
  have hsP : s≤P := (sq_le_sq₀ hs (by linarith)).mp (by linarith)
  have h7 : y^7≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h8 : y^8≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h9 : y^9≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h10 : y^10≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have hupper : P^2-s^2≤3969*y^6/65536 := by rw [hid]; linarith only [h7,h8,h9,h10]
  have hm : (P-s)*(63/256)≤(P-s)*(P+s) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsP)
  exact ⟨sub_nonneg.mpr hsP,by nlinarith only [hm,hupper]⟩

/-- Twelfth-order uniform remainder for the symmetric square root after
the tenth-power term, valid even at ±1. -/
theorem symmetric_sqrt_duodecic {x : ℝ} (hx : |x|≤1) :
    let p := 1-x^2/8-5*x^4/128-21*x^6/1024-429*x^8/32768-2431*x^10/262144
    let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
    0≤p-S ∧ p-S≤(1/4)*x^12 := by
  dsimp only
  let y := x^2
  let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
  let p := 1-y/8-5*y^2/128-21*y^3/1024-429*y^4/32768-2431*y^5/262144
  let P := 1-y/2-y^2/8-y^3/16-5*y^4/128-7*y^5/256
  let s := Real.sqrt (1-y)
  rw [show x^4=y^2 by dsimp [y]; ring,show x^6=y^3 by dsimp [y]; ring,
    show x^8=y^4 by dsimp [y]; ring,show x^10=y^5 by dsimp [y]; ring,
    show x^12=y^6 by dsimp [y]; ring]
  change 0≤p-S ∧ p-S≤(1/4)*y^6
  have h0 : 0≤y := sq_nonneg _
  have h1 : y≤1 := by simpa [y,sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y^2≤1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3≤1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hy4 : y^4≤1 := by simpa using pow_le_pow_left₀ h0 h1 4
  have hy5 : y^5≤1 := by simpa using pow_le_pow_left₀ h0 h1 5
  have hs : 0≤S := by dsimp [S]; positivity
  have hp : (3:ℝ)/4≤p := by dsimp [p]; linarith
  have hra : 0≤1+x := by linarith [(abs_le.mp hx).1]
  have hrb : 0≤1-x := by linarith [(abs_le.mp hx).2]
  have hSsq : S^2=(1+s)/2 := by
    have hh : Real.sqrt (1+x)*Real.sqrt (1-x)=s := by
      rw [←Real.sqrt_mul hra]
      dsimp [s,y]
      congr 1
      ring
    dsimp [S]
    nlinarith only [Real.sq_sqrt hra,Real.sq_sqrt hrb,hh]
  have hP : 0≤P-s ∧ P-s≤(63/256)*y^6 := innerSextic h0 h1
  have hrem : p^2-(1+P)/2=7889*y^6/2097152+5291*y^7/4194304+
      592449*y^8/1073741824+1042899*y^9/4294967296+5909761*y^10/68719476736 := by
    dsimp [p,P]; ring
  have hrem0 : 0≤p^2-(1+P)/2 := by rw [hrem]; positivity
  have h7 : y^7≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h8 : y^8≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h9 : y^9≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h10 : y^10≤y^6 := pow_le_pow_of_le_one h0 h1 (by decide)
  have hrem1 : p^2-(1+P)/2≤(1/100)*y^6 := by
    rw [hrem]
    linarith only [h7,h8,h9,h10,pow_nonneg h0 6]
  have hSp : S≤p := (sq_le_sq₀ hs (by linarith)).mp (by rw [hSsq]; linarith [hP.1])
  have hm : (p-S)*(3/4)≤(p-S)*(p+S) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hSp)
  have hd : p^2-S^2≤(3/16)*y^6 := by
    rw [hSsq]
    linarith only [hrem1,hP.2,pow_nonneg h0 6]
  exact ⟨sub_nonneg.mpr hSp,by nlinarith only [hm,hd]⟩

#print axioms symmetric_sqrt_duodecic
end ShellAngularDuodecic

namespace VarianceAngularCubic
theorem angular_quintic_remainder_of_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hB : |B|  ≤  1) (hs : ∀ᵐ x ∂μ, |x|  ≤  1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x, x^8 ∂μ = 105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x, x^10 ∂μ = 945/(d*(d+2)*(d+4)*(d+6)*(d+8)))
    (h₁₂ : ∫ x, x^12 ∂μ = 10395/(d*(d+2)*(d+4)*(d+6)*(d+8)*(d+10))) :
    let m := ∫ x, Real.sqrt (1-B*x) ∂μ
    let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))-45045*B^8/(32768*(d*(d+2)*(d+4)*(d+6)))-2297295*B^10/(262144*(d*(d+2)*(d+4)*(d+6)*(d+8)))
    0  ≤  p-m ∧ p-m  ≤  10395*B^12/(4*(d*(d+2)*(d+4)*(d+6)*(d+8)*(d+10))) := by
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
  let p := fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6-(429*B^8/32768)*x^8-(2431*B^10/262144)*x^10
  have ip₂ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2) μ :=
    (integrable_const (1:ℝ)).sub ((hp 2).const_mul _)
  have ip₄ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4) μ :=
    ip₂.sub ((hp 4).const_mul _)
  have ip₆ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6) μ :=
    ip₄.sub ((hp 6).const_mul _)
  have ip₈ : Integrable (fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4-(21*B^6/1024)*x^6-(429*B^8/32768)*x^8) μ :=
    ip₆.sub ((hp 8).const_mul _)
  have ip : Integrable p μ := ip₈.sub ((hp 10).const_mul _)
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hpval : (∫ x, p x ∂μ) =
      1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))-45045*B^8/(32768*(d*(d+2)*(d+4)*(d+6)))-2297295*B^10/(262144*(d*(d+2)*(d+4)*(d+6)*(d+8))) := by
    dsimp [p]
    rw [integral_sub ip₈ ((hp 10).const_mul (2431*B^10/262144)),
      integral_sub ip₆ ((hp 8).const_mul (429*B^8/32768)),
      integral_sub ip₄ ((hp 6).const_mul (21*B^6/1024)),
      integral_sub ip₂ ((hp 4).const_mul (5*B^4/128)),
      integral_sub (integrable_const (1:ℝ)) ((hp 2).const_mul (B^2/8))]
    simp only [integral_const, hμ, one_smul, integral_const_mul, h₂, h₄, h₆, h₈, h₁₀]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hpval, ← integral_sub ip hi]
  have hae : ∀ᵐ x ∂μ,
      0  ≤  p x-symSqrt (B*x) ∧ p x-symSqrt (B*x)  ≤  (B^12/4)*x^12 := by
    filter_upwards [hbx] with x hx
    have hh := ShellAngularDuodecic.symmetric_sqrt_duodecic hx
    change 0  ≤  1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768-2431*(B*x)^10/262144-symSqrt (B*x) ∧
      1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768-2431*(B*x)^10/262144-symSqrt (B*x)  ≤  (1/4 : ℝ)*(B*x)^12 at hh
    rw [show 1-(B*x)^2/8-5*(B*x)^4/128-21*(B*x)^6/1024-429*(B*x)^8/32768-2431*(B*x)^10/262144 = p x by dsimp [p]; ring,
      show (1/4 : ℝ)*(B*x)^12 = (B^12/4)*x^12 by ring] at hh
    exact hh
  refine ⟨integral_nonneg_of_ae (hae.mono fun _ hx => hx.1), ?_⟩
  calc
    _  ≤  ∫ x, (B^12/4)*x^12 ∂μ :=
      integral_mono_ae (ip.sub hi) ((hp 12).const_mul _) (hae.mono fun _ hx => hx.2)
    _ = _ := by rw [integral_const_mul,h₁₂]; simp only [div_eq_mul_inv,mul_inv_rev]; ring


#print axioms angular_quintic_remainder_of_moments
end VarianceAngularCubic

