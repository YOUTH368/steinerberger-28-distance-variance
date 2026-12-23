/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace ShellFourthElementary
theorem exp_cubic_error {x : ℝ} (hx : |x|≤1) :
    |Real.exp x-(1+x+x^2/2+x^3/6)|≤3*x^4 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 4
  have hc : Complex.exp (x:ℂ) - ∑ m ∈ Finset.range 4, (x:ℂ)^m / m.factorial =
      ((Real.exp x-(1+x+x^2/2+x^3/6):ℝ):ℂ) := by
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial,Complex.ofReal_exp]
  rw [hc,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have h' := h
  have he : Real.exp |x|≤3 := by
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := |x|) (by simpa using hx))).2
    have hh2 : |x|^2≤|x| := by nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    linarith only [hh,hh2,hx]
  have hh := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) 4)
  rw [← abs_pow] at hh
  rw [abs_of_nonneg (by positivity : 0≤x^4)] at hh
  rw [← abs_pow,abs_of_nonneg (by positivity : 0≤x^4)] at h'
  exact h'.trans (by linarith only [hh])

theorem cosh_quadratic_error {y : ℝ} (hy : |y|≤1) :
    |Real.cosh y-(1+y^2/2)|≤3*y^4 := by
  have h := exp_cubic_error hy
  have h' := exp_cubic_error (by simpa only [abs_neg] using hy : |-y|≤1)
  have he : Real.cosh y-(1+y^2/2) =
    (Real.exp y-(1+y+y^2/2+y^3/6)+
     (Real.exp (-y)-(1+(-y)+(-y)^2/2+(-y)^3/6)))/2 := by
    rw [Real.cosh_eq]
    ring
  rw [he,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),div_le_iff₀ (by norm_num)]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [h,h']

theorem inv_cosh_sq_quadratic_error {y : ℝ} (hy : |y|≤1) :
    |(Real.cosh y)⁻¹^2-(1-y^2)|≤64*y^4 := by
  let c := Real.cosh y
  have hc1 : 1≤c := Real.one_le_cosh _
  have hc0 : 0<c := by linarith
  have hy2 : y^2≤1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hy4 : y^4≤y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have h := cosh_quadratic_error hy
  change |c-(1+y^2/2)|≤3*y^4 at h
  have hc5 : c≤5 := by linarith [(abs_le.mp h).2]
  have hs : |c^2-(1+y^2)|≤24*y^4 := by
    rw [show c^2-(1+y^2)=(c-(1+y^2/2))*(c+1+y^2/2)+y^4/4 by ring]
    have h0 : 0≤c+1+y^2/2 := by positivity
    have hB : c+1+y^2/2≤7 := by linarith
    have hh := abs_add_le ((c-(1+y^2/2))*(c+1+y^2/2)) (y^4/4)
    rw [abs_mul,abs_of_nonneg h0,abs_of_nonneg (by positivity : 0≤y^4/4)] at hh
    have hm := mul_le_mul h hB h0 (by positivity : 0≤3*y^4)
    nlinarith only [hh,hm,pow_nonneg (sq_nonneg y) 2]
  have hd : 1≤c^2 := by nlinarith [sq_nonneg c]
  have hprod : |(c⁻¹^2-(1-y^2))*c^2|≤64*y^4 := by
    rw [show (c⁻¹^2-(1-y^2))*c^2=
      (1-y^2)*(1+y^2-c^2)+y^4 by field_simp [hc0.ne']; ring]
    have h0 : 0≤1-y^2 := by linarith
    have h1 : 1-y^2≤1 := by linarith [sq_nonneg y]
    have hh := abs_add_le ((1-y^2)*(1+y^2-c^2)) (y^4)
    rw [abs_mul,abs_of_nonneg h0,abs_of_nonneg (by positivity : 0≤y^4),
      show 1+y^2-c^2=-(c^2-(1+y^2)) by ring,abs_neg] at hh
    have hm := mul_le_mul h1 hs (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    rw [show -(c^2-(1+y^2))=1+y^2-c^2 by ring] at hh
    nlinarith only [hh,hm,pow_nonneg (sq_nonneg y) 2]
  rw [abs_mul,abs_of_nonneg (sq_nonneg c)] at hprod
  exact (le_mul_of_one_le_right (abs_nonneg _) hd).trans hprod


end ShellFourthElementary

namespace ShellMeanThird
open ShellFourthElementary

def quarticFactor (t c : ℝ) : ℝ :=
  1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-
    45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t))

def angularPoly4 (t y : ℝ) : ℝ :=
  1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8+75*t^4/32768+15*t^2*y^2/64

/-- Fourth-order Taylor polynomial of the angular quartic truncation, on
a box |y| ≤ Bt, |y| ≤ 1. This analytic estimate is independent of radial integration. -/
theorem angular_quartic_error {t B y : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (_hB : 0 ≤ B) (hy : |y| ≤ 1) (hyB : |y| ≤ B*t) :
    |quarticFactor t ((Real.cosh y)⁻¹^2)-angularPoly4 t y| ≤ 
       (200*B^4+500*B^2+200)*t^5 := by
  let c := (Real.cosh y)⁻¹^2
  have hcosh := Real.one_le_cosh y
  have hcosh0 := Real.cosh_pos y
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr hcosh0.le) (inv_le_one_of_one_le₀ hcosh) 2
  have hy2 : y^2 ≤ 1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hy4 : y^4 ≤ y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have h2B : y^2 ≤ B^2*t^2 := by
    rw [←sq_abs]
    have hh := pow_le_pow_left₀ (abs_nonneg y) hyB 2
    nlinarith only [hh]
  have h4B : y^4 ≤ B^4*t^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hyB 4
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^4)] at hh
    nlinarith only [hh]
  have hrem : |c-(1-y^2)| ≤ 64*y^4 := inv_cosh_sq_quadratic_error hy
  have hδ : 1-c ≤ 65*y^2 := by linarith [(abs_le.mp hrem).1]
  have hc2 : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc1 2
  have hc3 : c^3 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc1 3
  have hc4 : c^4 ≤ 1 := by simpa using pow_le_pow_left₀ hc hc1 4
  have hrem2 : |c^2-(1-2*y^2)| ≤ 129*y^4 := by
    rw [show c^2-(1-2*y^2)=(c-(1-y^2))*(c+1-y^2)+y^4 by ring]
    have h0 : 0 ≤ c+1-y^2 := by linarith
    have h1 : c+1-y^2 ≤ 2 := by linarith [sq_nonneg y]
    have hh := abs_add_le ((c-(1-y^2))*(c+1-y^2)) (y^4)
    rw [abs_mul,abs_of_nonneg h0,abs_of_nonneg (by positivity : 0 ≤ y^4)] at hh
    have hm := mul_le_mul hrem h1 h0 (show 0 ≤ 64*y^4 by positivity)
    nlinarith only [hh,hm]
  have hd33 : |c^3-1| ≤ 195*y^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc3),neg_sub,show 1-c^3=(1-c)*(1+c+c^2) by ring]
    have hh := mul_le_mul hδ (show 1+c+c^2 ≤ 3 by linarith)
      (show 0 ≤ 1+c+c^2 by positivity) (show 0 ≤ 65*y^2 by positivity)
    linarith only [hh]
  have hd44 : |c^4-1| ≤ 260*y^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc4),neg_sub,show 1-c^4=(1-c)*(1+c+c^2+c^3) by ring]
    have hh := mul_le_mul hδ (show 1+c+c^2+c^3 ≤ 4 by linarith)
      (show 0 ≤ 1+c+c^2+c^3 by positivity) (show 0 ≤ 65*y^2 by positivity)
    linarith only [hh]
  have hd : 0<1+2*t := by positivity
  have hd' : 0<(1+2*t)*(1+4*t) := by positivity
  have hd'' : 0<(1+2*t)*(1+4*t)*(1+6*t) := by positivity
  have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : t^3 ≤ t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have ht4 : t^4 ≤ t^3 := by nlinarith only [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  have he1 : |(-t*c/8)-(-t/8+t*y^2/8)| ≤ 8*B^4*t^5 := by
    rw [show -t*c/8-(-t/8+t*y^2/8)=-(t*(c-(1-y^2))/8) by ring,
      abs_neg,abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (by norm_num : 0 ≤ (8:ℝ))]
    have h1 := mul_le_mul_of_nonneg_left hrem ht
    have h2 := mul_le_mul_of_nonneg_left h4B ht
    linarith only [h1,h2]
  have hsec : |c^2/(1+2*t)-(1-2*t+4*t^2-2*y^2)| ≤ (129*B^4+4*B^2+8)*t^3 := by
    rw [show c^2/(1+2*t)-(1-2*t+4*t^2-2*y^2)=
      ((c^2-(1-2*y^2))-8*t^3+4*t*y^2)/(1+2*t) by field_simp [hd.ne']; ring,
      abs_div,abs_of_pos hd]
    have hNum := abs_add_le (c^2-(1-2*y^2)-8*t^3) (4*t*y^2)
    have hNum2 := abs_sub_le (c^2-(1-2*y^2)) 0 (8*t^3)
    rw [sub_zero, zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 8*t^3)] at hNum2
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*t*y^2)] at hNum
    have h4 := mul_le_mul_of_nonneg_left ht4 (show 0 ≤ B^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left h2B ht
    have hNum' : |c^2-(1-2*y^2)-8*t^3+4*t*y^2| ≤ (129*B^4+4*B^2+8)*t^3 :=
      by nlinarith only [hNum,hNum2,hrem2,h4B,h4,h2]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hNum'
  have he2 : |(-15*t^2*c^2/(128*(1+2*t)))-(-15*t^2/128+30*t^3/128-60*t^4/128+30*t^2*y^2/128)| ≤ 
      (16*B^4+B^2+1)*t^5 := by
    rw [show -15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128-60*t^4/128+30*t^2*y^2/128)=
      -(15*t^2/128)*(c^2/(1+2*t)-(1-2*t+4*t^2-2*y^2)) by field_simp [hd.ne']; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 15*t^2/128)]
    have hh := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 15*t^2/128 by positivity)
    nlinarith only [hh,show 0 ≤ B^4*t^5 by positivity,show 0 ≤ B^2*t^5 by positivity,show 0 ≤ t^5 by positivity]
  have hthird : |c^3/((1+2*t)*(1+4*t))-(1-6*t)| ≤ (195*B^2+76)*t^2 := by
    rw [show c^3/((1+2*t)*(1+4*t))-(1-6*t)=(c^3-1+(28*t^2+48*t^3))/((1+2*t)*(1+4*t))
      by field_simp [hd.ne',show 1+4*t≠0 by positivity]; ring,abs_div,abs_of_pos hd']
    have hh := abs_add_le (c^3-1) (28*t^2+48*t^3)
    rw [abs_of_nonneg (by positivity : 0 ≤ 28*t^2+48*t^3)] at hh
    have hNum : |c^3-1+(28*t^2+48*t^3)| ≤ (195*B^2+76)*t^2 := by linarith only [hh,hd33,h2B,ht3]
    exact (div_le_self (abs_nonneg _) (by nlinarith only [ht,sq_nonneg t])).trans hNum
  have he3 : |(-315*t^3*c^3/(1024*(1+2*t)*(1+4*t)))-(-315*t^3/1024+1890*t^4/1024)| ≤ 
      (61*B^2+24)*t^5 := by
    rw [show -315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-(-315*t^3/1024+1890*t^4/1024)=
      -(315*t^3/1024)*(c^3/((1+2*t)*(1+4*t))-(1-6*t))
      by field_simp [hd.ne',show 1+4*t≠0 by positivity]; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 315*t^3/1024)]
    have hh := mul_le_mul_of_nonneg_left hthird (show 0 ≤ 315*t^3/1024 by positivity)
    nlinarith only [hh,show 0 ≤ B^2*t^5 by positivity,show 0 ≤ t^5 by positivity]
  have hfourth : |c^4/((1+2*t)*(1+4*t)*(1+6*t))-1| ≤ (260*B^2+104)*t := by
    rw [show c^4/((1+2*t)*(1+4*t)*(1+6*t))-1=
      (c^4-1-(12*t+44*t^2+48*t^3))/((1+2*t)*(1+4*t)*(1+6*t))
      by field_simp [hd.ne',show 1+4*t≠0 by positivity,show 1+6*t≠0 by positivity]; ring,
      abs_div,abs_of_pos hd'']
    have hh := abs_add_le (c^4-1) (-(12*t+44*t^2+48*t^3))
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 12*t+44*t^2+48*t^3),←sub_eq_add_neg] at hh
    have hb2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg B)
    have hNum : |c^4-1-(12*t+44*t^2+48*t^3)| ≤ (260*B^2+104)*t := by
      linarith only [hh,hd44,h2B,hb2,ht2,ht3]
    exact (div_le_self (abs_nonneg _) (by nlinarith only [ht,sq_nonneg t,pow_nonneg ht 3])).trans hNum
  have he4 : |(-45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t)))-(-45045*t^4/32768)| ≤ 
      (358*B^2+143)*t^5 := by
    rw [show -45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t))-(-45045*t^4/32768)=
      -(45045*t^4/32768)*(c^4/((1+2*t)*(1+4*t)*(1+6*t))-1)
      by field_simp [hd.ne',show 1+4*t≠0 by positivity,show 1+6*t≠0 by positivity]; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 45045*t^4/32768)]
    have hh := mul_le_mul_of_nonneg_left hfourth (show 0 ≤ 45045*t^4/32768 by positivity)
    nlinarith only [hh,show 0 ≤ B^2*t^5 by positivity,show 0 ≤ t^5 by positivity]
  unfold angularPoly4 quarticFactor
  change |1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-
    45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t))-
    (1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8+75*t^4/32768+15*t^2*y^2/64)| ≤ _
  let e1 := -t*c/8-(-t/8+t*y^2/8)
  let e2 := -15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128-60*t^4/128+30*t^2*y^2/128)
  let e3 := -315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-(-315*t^3/1024+1890*t^4/1024)
  let e4 := -45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t))-(-45045*t^4/32768)
  have heq : 1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-
      45045*t^4*c^4/(32768*(1+2*t)*(1+4*t)*(1+6*t))-
      (1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8+75*t^4/32768+15*t^2*y^2/64)=e1+e2+e3+e4 := by
    dsimp [e1,e2,e3,e4]
    ring
  rw [heq]
  have htri := abs_add_le (e1+e2+e3) e4
  have htri3 := abs_add_le (e1+e2) e3
  have htri2 := abs_add_le e1 e2
  change |e1| ≤ _ at he1
  change |e2| ≤ _ at he2
  change |e3| ≤ _ at he3
  change |e4| ≤ _ at he4
  nlinarith only [htri,htri3,htri2,he1,he2,he3,he4,show 0 ≤ B^4*t^5 by positivity,
    show 0 ≤ B^2*t^5 by positivity,show 0 ≤ t^5 by positivity]

#print axioms angular_quartic_error
end ShellMeanThird
