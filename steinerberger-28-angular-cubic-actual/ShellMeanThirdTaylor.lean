/- SPDX-License-Identifier: MIT -/
import ShellActualResidualLipschitz
import Mathlib.Analysis.Complex.Exponential

set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

noncomputable section
open ShellMeanTaylor ShellMeanAngular ShellMeanProduct
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace ShellMeanThird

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

theorem sqrt_cosh_quadratic_error {y : ℝ} (hy : |y|≤1) :
    |Real.sqrt (Real.cosh y)-(1+y^2/4)|≤4*y^4 := by
  let s := Real.sqrt (Real.cosh y)
  let P := 1+y^2/4
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=Real.cosh y := Real.sq_sqrt (Real.cosh_pos _).le
  have hP : 1≤P := by dsimp [P]; linarith [sq_nonneg y]
  have hden : 1 ≤ s+P := by linarith
  have h0 : 0 ≤ s+P := by linarith
  have he : (s-P)*(s+P)=Real.cosh y-(1+y^2/2)-y^4/16 := by
    dsimp [P]
    rw [show (s-(1+y^2/4))*(s+(1+y^2/4))=s^2-(1+y^2/4)^2 by ring,hs2]
    ring
  have hh : |(s-P)*(s+P)|≤4*y^4 := by
    rw [he]
    have h := cosh_quadratic_error hy
    have hb := abs_add_le (Real.cosh y-(1+y^2/2)) (-(y^4/16))
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤y^4/16),←sub_eq_add_neg] at hb
    nlinarith only [h,hb,pow_nonneg (sq_nonneg y) 2]
  rw [abs_mul,abs_of_nonneg h0] at hh
  exact (le_mul_of_one_le_right (abs_nonneg _) hden).trans hh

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

#print axioms exp_cubic_error
#print axioms cosh_quadratic_error
#print axioms sqrt_cosh_quadratic_error
#print axioms inv_cosh_sq_quadratic_error

private def angularPoly3 (t y : ℝ) := 1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8

theorem angular_cubic_error {t B y : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (hB : 0≤B) (hy : |y|≤1) (hyB : |y|≤B*t) :
    |cubicFactor t ((Real.cosh y)⁻¹^2)-angularPoly3 t y| ≤
      (8*B^4+20*B^2+1+64*B^2+5)*t^4 := by
  let c := (Real.cosh y)⁻¹^2
  have hcosh : 1≤Real.cosh y := Real.one_le_cosh _
  have hcosh0 : 0<Real.cosh y := Real.cosh_pos _
  have hc : 0≤c := by dsimp [c]; positivity
  have hc1 : c≤1 := by
    dsimp [c]; have hh : (Real.cosh y)⁻¹≤1 := inv_le_one_of_one_le₀ hcosh
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr hcosh0.le) hh 2
  have hy2 : y^2≤1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hy4 : y^4≤y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have h2B : y^2≤B^2*t^2 := by
    rw [←sq_abs]
    have hh := pow_le_pow_left₀ (abs_nonneg y) hyB 2
    nlinarith only [hh]
  have h4B : y^4≤B^4*t^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hyB 4
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤y^4)] at hh
    nlinarith only [hh]
  have hrem : |c-(1-y^2)|≤64*y^4 := inv_cosh_sq_quadratic_error hy
  have hδ : 1-c≤65*y^2 := by linarith [(abs_le.mp hrem).1]
  have hc2 : c^2≤1 := by simpa using pow_le_pow_left₀ hc hc1 2
  have hc3 : c^3≤1 := by simpa using pow_le_pow_left₀ hc hc1 3
  have hd22 : |c^2-1|≤130*y^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc2),neg_sub,show 1-c^2=(1-c)*(1+c) by ring]
    have hh := mul_le_mul hδ (show 1+c≤2 by linarith) (show 0≤1+c by positivity)
      (show 0≤65*y^2 by positivity)
    linarith only [hh]
  have hd33 : |c^3-1|≤195*y^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hc3),neg_sub,show 1-c^3=(1-c)*(1+c+c^2) by ring]
    have hh := mul_le_mul hδ (show 1+c+c^2≤3 by linarith)
      (show 0≤1+c+c^2 by positivity) (show 0≤65*y^2 by positivity)
    linarith only [hh]
  have hd := show 0<1+2*t by positivity
  have hd' := show 0<(1+2*t)*(1+4*t) by positivity
  have ht2 : t^2≤t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht5 : t^5≤t^4 := by nlinarith only [mul_nonneg (pow_nonneg ht 4) (sub_nonneg.mpr ht1)]
  have he1 : |(-t*c/8)-(-t/8+t*y^2/8)|≤8*B^4*t^4 := by
    rw [show -t*c/8-(-t/8+t*y^2/8)=-(t*(c-(1-y^2))/8) by ring,
      abs_neg,abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
    have h1 := mul_le_mul_of_nonneg_left hrem ht
    have h2 := mul_le_mul_of_nonneg_left h4B ht
    have h3 := mul_le_mul_of_nonneg_left ht5 (pow_nonneg hB 4)
    linarith only [h1,h2,h3]
  have hsec : |c^2/(1+2*t)-(1-2*t)|≤(130*B^2+4)*t^2 := by
    rw [show c^2/(1+2*t)-(1-2*t)=(c^2-1+4*t^2)/(1+2*t) by field_simp [hd.ne']; ring,
      abs_div,abs_of_pos hd]
    have hNum := abs_add_le (c^2-1) (4*t^2)
    rw [abs_of_nonneg (by positivity : 0≤4*t^2)] at hNum
    have hNum' : |c^2-1+4*t^2|≤(130*B^2+4)*t^2 := by
      linarith only [hNum,hd22,show 130*y^2≤130*(B^2*t^2) by linarith]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hNum'
  have he2 : |(-15*t^2*c^2/(128*(1+2*t)))-(-15*t^2/128+30*t^3/128)|≤
      (20*B^2+1)*t^4 := by
    rw [show -15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128)=
      -(15*t^2/128)*(c^2/(1+2*t)-(1-2*t)) by field_simp [hd.ne']; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤15*t^2/128)]
    have hh := mul_le_mul_of_nonneg_left hsec (show 0≤15*t^2/128 by positivity)
    nlinarith only [hh,show 0≤B^2*t^4 by positivity,show 0≤t^4 by positivity]
  have hthird : |c^3/((1+2*t)*(1+4*t))-1|≤(195*B^2+14)*t := by
    rw [show c^3/((1+2*t)*(1+4*t))-1=(c^3-1-(6*t+8*t^2))/((1+2*t)*(1+4*t))
      by field_simp [hd.ne',show 1+4*t≠0 by positivity]; ring,abs_div,abs_of_pos hd']
    have hNum := abs_add_le (c^3-1) (-(6*t+8*t^2))
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤6*t+8*t^2),←sub_eq_add_neg] at hNum
    have hB2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg B)
    have hNum' : |c^3-1-(6*t+8*t^2)|≤(195*B^2+14)*t := by
      linarith only [hNum,hd33,h2B,hB2,ht2]
    have hden : 1≤(1+2*t)*(1+4*t) := by nlinarith only [ht,sq_nonneg t]
    exact (div_le_self (abs_nonneg _) hden).trans hNum'
  have he3 : |(-315*t^3*c^3/(1024*(1+2*t)*(1+4*t)))-(-315*t^3/1024)|≤
      (64*B^2+5)*t^4 := by
    rw [show -315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-(-315*t^3/1024)=
      -(315*t^3/1024)*(c^3/((1+2*t)*(1+4*t))-1)
      by field_simp [hd.ne',show 1+4*t≠0 by positivity]; ring,
      abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤315*t^3/1024)]
    have hh := mul_le_mul_of_nonneg_left hthird (show 0≤315*t^3/1024 by positivity)
    nlinarith only [hh,show 0≤B^2*t^4 by positivity,show 0≤t^4 by positivity]
  unfold angularPoly3 cubicFactor
  change |1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-
    (1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8)|≤_
  rw [show 1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-
    (1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8)=
    (-t*c/8-(-t/8+t*y^2/8))+
    (-15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128))+
    (-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-(-315*t^3/1024)) by ring]
  have hh := abs_add_le (-t*c/8-(-t/8+t*y^2/8))
    (-15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128))
  have hh' := abs_add_le ((-t*c/8-(-t/8+t*y^2/8))+
    (-15*t^2*c^2/(128*(1+2*t))-(-15*t^2/128+30*t^3/128)))
    (-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))-(-315*t^3/1024))
  linarith only [hh,hh',he1,he2,he3]

#print axioms angular_cubic_error

private def radialPoly3 (x y : ℝ) : ℝ :=
  1+x+x^2/2+y^2/4+x^3/6+x*y^2/4

theorem radial_cubic_error {t B x y : ℝ}
    (_ht : 0≤t) (_hB : 0≤B) (hx0 : x≤0)
    (hx : |x|≤1) (hy : |y|≤1) (hxB : |x|≤B*t) (hyB : |y|≤B*t) :
    |Real.exp x*Real.sqrt (Real.cosh y)-radialPoly3 x y|≤11*B^4*t^4 := by
  let P := 1+x+x^2/2+x^3/6
  let Q := 1+y^2/4
  have hE := exp_cubic_error hx
  have hS := sqrt_cosh_quadratic_error hy
  have hexp : 0<Real.exp x := Real.exp_pos _
  have hE1 : Real.exp x≤1 := Real.exp_le_one_iff.mpr hx0
  have hy2 : y^2≤1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hx2 : x^2≤1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hx3 : |x^3|≤x^2 := by
    rw [abs_pow,←sq_abs]
    nlinarith only [mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr hx)]
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hQ2 : Q≤2 := by dsimp [Q]; linarith
  have hX4 := pow_le_pow_left₀ (abs_nonneg x) hxB 4
  have hY4 := pow_le_pow_left₀ (abs_nonneg y) hyB 4
  rw [←abs_pow,abs_of_nonneg (by positivity : 0≤x^4)] at hX4
  rw [←abs_pow,abs_of_nonneg (by positivity : 0≤y^4)] at hY4
  have heq : Real.exp x*Real.sqrt (Real.cosh y)-P*Q =
      Real.exp x*(Real.sqrt (Real.cosh y)-Q)+Q*(Real.exp x-P) := by ring
  have h1 : |Real.exp x*Real.sqrt (Real.cosh y)-P*Q|≤
      4*y^4+6*x^4 := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hexp,abs_of_nonneg hQ]
    have hS' : Real.exp x*|Real.sqrt (Real.cosh y)-Q|≤1*(4*y^4) :=
      mul_le_mul hE1 hS (abs_nonneg _) (by norm_num)
    have hE' : Q*|Real.exp x-P|≤2*(3*x^4) :=
      mul_le_mul hQ2 hE (abs_nonneg _) (by norm_num)
    linarith only [hS',hE']
  have hX2 := pow_le_pow_left₀ (abs_nonneg x) hxB 2
  have hY2 := pow_le_pow_left₀ (abs_nonneg y) hyB 2
  have h2 : |P*Q-radialPoly3 x y|≤(1:ℝ)/4*x^2*y^2 := by
    rw [show P*Q-radialPoly3 x y=(x^2/2+x^3/6)*y^2/4 by
      unfold P Q radialPoly3; ring,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),
      abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    have hh := abs_add_le (x^2/2) (x^3/6)
    rw [abs_div,abs_div,abs_of_nonneg (sq_nonneg x),
      abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (by norm_num : (0:ℝ)≤6)] at hh
    have hb : |x^2/2+x^3/6|≤x^2 := by linarith only [hh,hx3,sq_nonneg x]
    have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
    linarith only [hm]
  have h3 : x^2*y^2≤B^4*t^4 := by
    have hm := mul_le_mul hX2 hY2 (sq_nonneg |y|) (sq_nonneg (B*t))
    rw [sq_abs,sq_abs] at hm
    nlinarith only [hm]
  have hh := abs_add_le (Real.exp x*Real.sqrt (Real.cosh y)-P*Q) (P*Q-radialPoly3 x y)
  rw [show Real.exp x*Real.sqrt (Real.cosh y)-P*Q+(P*Q-radialPoly3 x y)=
      Real.exp x*Real.sqrt (Real.cosh y)-radialPoly3 x y by ring] at hh
  nlinarith only [hh,h1,h2,h3,hX4,hY4,show 0≤B^4*t^4 by positivity]

#print axioms radial_cubic_error

private theorem trunc_mul {t C f1 f2 f3 a1 a2 a3 : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hC : 0≤C)
    (hf1 : |f1|≤C*t) (hf2 : |f2|≤C*t^2) (hf3 : |f3|≤C*t^3)
    (ha1 : |a1|≤C*t) (ha2 : |a2|≤C*t^2) (ha3 : |a3|≤C*t^3) :
    |(1+f1+f2+f3)*(1+a1+a2+a3)-
      (1+f1+a1+f2+a2+f1*a1+f3+a3+f1*a2+f2*a1)|≤6*C^2*t^4 := by
  have ht2 : t^2≤t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : t^3≤t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have ha23 : |a2+a3|≤2*C*t^2 := by
    have hh := mul_le_mul_of_nonneg_left ht3 hC
    linarith only [abs_add_le a2 a3,ha2,ha3,hh]
  have ha123 : |a1+a2+a3|≤3*C*t := by
    have hh := mul_le_mul_of_nonneg_left ht2 hC
    have hh' := mul_le_mul_of_nonneg_left (ht3.trans ht2) hC
    linarith only [abs_add_le a1 a2,abs_add_le (a1+a2) a3,ha1,ha2,ha3,hh,hh']
  rw [show (1+f1+f2+f3)*(1+a1+a2+a3)-
      (1+f1+a1+f2+a2+f1*a1+f3+a3+f1*a2+f2*a1)=
      f1*a3+f2*(a2+a3)+f3*(a1+a2+a3) by ring]
  have h1 : |f1*a3|≤C^2*t^4 := by
    rw [abs_mul]
    have hh := mul_le_mul hf1 ha3 (abs_nonneg _) (show 0≤C*t by positivity)
    linarith only [hh]
  have h2 : |f2*(a2+a3)|≤2*C^2*t^4 := by
    rw [abs_mul]
    have hh := mul_le_mul hf2 ha23 (abs_nonneg _) (show 0≤C*t^2 by positivity)
    linarith only [hh]
  have h3 : |f3*(a1+a2+a3)|≤3*C^2*t^4 := by
    rw [abs_mul]
    have hh := mul_le_mul hf3 ha123 (abs_nonneg _) (show 0≤C*t^3 by positivity)
    linarith only [hh]
  linarith only [abs_add_le (f1*a3) (f2*(a2+a3)),
    abs_add_le (f1*a3+f2*(a2+a3)) (f3*(a1+a2+a3)),h1,h2,h3]

private def fullPoly3 (t x y : ℝ) : ℝ :=
  1+x-t/8 + (x^2/2+y^2/4-15*t^2/128-t*x/8) +
    (x^3/6+x*y^2/4-75*t^3/1024+t*y^2/8-15*t^2*x/128-t*(x^2/2+y^2/4)/8)

theorem radial_angular_truncation {t B x y : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (hB : 0≤B) (hxB : |x|≤B*t) (hyB : |y|≤B*t) :
    |radialPoly3 x y*angularPoly3 t y-fullPoly3 t x y|≤
      6*(1+B+B^2+B^3)^2*t^4 := by
  let C := 1+B+B^2+B^3
  have hC : 0≤C := by dsimp [C]; positivity
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hxB 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg y) hyB 2
  rw [sq_abs] at hx2 hy2
  have hx3 := pow_le_pow_left₀ (abs_nonneg x) hxB 3
  rw [←abs_pow] at hx3
  have h1 : |x|≤C*t := by
    refine hxB.trans (mul_le_mul_of_nonneg_right ?_ ht)
    dsimp [C]; nlinarith only [sq_nonneg B,pow_nonneg hB 3]
  have h2 : |x^2/2+y^2/4|≤C*t^2 := by
    rw [abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (show B^2≤C by dsimp [C]; nlinarith only [hB,pow_nonneg hB 3]) (sq_nonneg t)
    nlinarith only [hx2,hy2,hh,show 0≤B^2*t^2 by positivity]
  have h3 : |x^3/6+x*y^2/4|≤C*t^3 := by
    have hh := abs_add_le (x^3/6) (x*y^2/4)
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),
      abs_of_nonneg (by norm_num : (0:ℝ)≤6),abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at hh
    have hm := mul_le_mul hxB hy2 (sq_nonneg y) (show 0≤B*t by positivity)
    have hh' := mul_le_mul_of_nonneg_right
      (show B^3≤C by dsimp [C]; nlinarith only [hB,sq_nonneg B]) (pow_nonneg ht 3)
    nlinarith only [hh,hm,hx3,hh',show 0≤B^3*t^3 by positivity]
  have ha1 : |-(t/8)|≤C*t := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    have hC1 : 1≤C := by dsimp [C]; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
    have hh := mul_le_mul_of_nonneg_right hC1 ht
    linarith only [hh,ht]
  have ha2 : |-(15*t^2/128)|≤C*t^2 := by
    rw [abs_neg,abs_of_nonneg (by positivity)]
    have hC1 : 1≤C := by dsimp [C]; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
    have hh := mul_le_mul_of_nonneg_right hC1 (sq_nonneg t)
    nlinarith only [hh,sq_nonneg t]
  have ha3 : |-(75*t^3/1024)+t*y^2/8|≤C*t^3 := by
    have hh := abs_add_le (-(75*t^3/1024)) (t*y^2/8)
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤75*t^3/1024),
      abs_of_nonneg (by positivity : 0≤t*y^2/8)] at hh
    have hC1 : 1+B^2≤C := by dsimp [C]; nlinarith only [hB,pow_nonneg hB 3]
    have hm := mul_le_mul_of_nonneg_right hy2 ht
    have hh' := mul_le_mul_of_nonneg_right hC1 (pow_nonneg ht 3)
    nlinarith only [hh,hm,hh',pow_nonneg ht 3,show 0≤B^2*t^3 by positivity]
  have hh := trunc_mul ht ht1 hC h1 h2 h3 ha1 ha2 ha3
  convert hh using 1; simp only [radialPoly3,angularPoly3,fullPoly3]; congr 1; ring

#print axioms radial_angular_truncation

theorem actual_kernel_third_error {t B a b : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hB : 0≤B) (hBt : B*t≤1)
    (ha : 0≤a) (hb : 0≤b) (haB : a≤B*t) (hbB : b≤B*t) :
    let x := -(a+b)/2
    let y := b-a
    |Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)*
        cubicFactor t (contrast a b)-fullPoly3 t x y| ≤
      (8*B^4+20*B^2+1+64*B^2+5+22*B^4+6*(1+B+B^2+B^3)^2)*t^4 := by
  dsimp only
  let x := -(a+b)/2
  let y := b-a
  let F := Real.exp x*Real.sqrt (Real.cosh y)
  let A := cubicFactor t ((Real.cosh y)⁻¹^2)
  let P := radialPoly3 x y
  let Q := angularPoly3 t y
  have hx0 : x≤0 := by dsimp [x]; linarith
  have hxB : |x|≤B*t := by rw [abs_of_nonpos hx0]; dsimp [x]; linarith
  have hyB : |y|≤B*t := by rw [abs_le]; dsimp [y]; constructor <;> linarith
  have hx := hxB.trans hBt
  have hy := hyB.trans hBt
  have hF : |F-P|≤11*B^4*t^4 := radial_cubic_error ht hB hx0 hx hy hxB hyB
  have hA : |A-Q|≤(8*B^4+20*B^2+1+64*B^2+5)*t^4 := angular_cubic_error ht ht1 hB hy hyB
  have hFid : Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2) = F := by
    have he : (Real.exp (-(2*a))+Real.exp (-(2*b)))/2 =
        Real.exp (2*x)*Real.cosh y := by
      rw [Real.cosh_eq]
      have he1 : Real.exp (2*x)*Real.exp y=Real.exp (-(2*a)) := by
        rw [←Real.exp_add]
        congr 1
        dsimp [x,y]; ring
      have he2 : Real.exp (2*x)*Real.exp (-y)=Real.exp (-(2*b)) := by
        rw [←Real.exp_add]
        congr 1
        dsimp [x,y]; ring
      linarith only [he1,he2]
    rw [he,Real.sqrt_mul (Real.exp_pos _).le,
      show Real.exp (2*x)=(Real.exp x)^2 by rw [pow_two,←Real.exp_add]; congr 1; ring,
      Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hAid : cubicFactor t (contrast a b) = A := by
    change cubicFactor t (contrast a b)=cubicFactor t ((Real.cosh y)⁻¹^2)
    rw [VarianceRadialError.contrast_eq_exp_ratio_sq,VarianceRadialError.ratio_exp_eq_inv_cosh]
    congr 3
    dsimp [y]; ring
  have hF0 : 0≤F := by dsimp [F]; positivity
  have hF1 : F≤1 := by
    rw [←hFid,Real.sqrt_le_iff]
    have hEa : Real.exp (-(2*a))≤1 := Real.exp_le_one_iff.mpr (by linarith)
    have hEb : Real.exp (-(2*b))≤1 := Real.exp_le_one_iff.mpr (by linarith)
    constructor <;> linarith
  have hQ : |Q|≤2 := by
    have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht ht1 2
    have ht3 : t^3≤1 := by simpa using pow_le_pow_left₀ ht ht1 3
    have hy2 : y^2≤1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [abs_le]
    dsimp [Q,angularPoly3]
    have hty : 0≤t*y^2 := by positivity
    have hty' : t*y^2≤1 := by nlinarith only [mul_le_mul ht1 hy2 (sq_nonneg y) (by norm_num : (0:ℝ)≤1)]
    constructor <;> linarith [pow_nonneg ht 2,pow_nonneg ht 3]
  have hMul : |F*A-P*Q|≤(8*B^4+20*B^2+1+64*B^2+5+22*B^4)*t^4 := by
    rw [show F*A-P*Q=F*(A-Q)+Q*(F-P) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul F (A-Q),abs_mul Q (F-P),abs_of_nonneg hF0]
    have h1 := mul_le_mul hF1 hA (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := mul_le_mul hQ hF (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [h1,h2]
  rw [hFid,hAid]
  have hh := abs_add_le (F*A-P*Q) (P*Q-fullPoly3 t x y)
  rw [show F*A-P*Q+(P*Q-fullPoly3 t x y)=F*A-fullPoly3 t x y by ring] at hh
  exact hh.trans (by linarith only [hMul,radial_angular_truncation ht ht1 hB hxB hyB])

#print axioms actual_kernel_third_error

open VarianceRadialError ShellMeanRadialDerivative ShellMeanWindow

private def shellThirdConstant (B : ℝ) : ℝ :=
  8*B^4+20*B^2+1+64*B^2+5+22*B^4+6*(1+B+B^2+B^3)^2+27

theorem actual_kernel_third_error_shifted {n : ℕ} (hn : 2≤n)
    {ε u v w : ℝ} (hε : 0<ε) (hu : ε≤u)
    (hv : v∈Icc (0:ℝ) 1) (hw : w∈Icc (0:ℝ) 1)
    (hsmall : (1/ε)*(1/((n:ℝ)+1))≤1) :
    let B := 1/ε
    let t := 1/((n:ℝ)+1)
    let a := t*shiftedLog u v
    let b := t*shiftedLog u w
    |shiftedActualKernel n u (v,w)-fullPoly3 t (-(a+b)/2) (b-a)|≤
      shellThirdConstant B*t^4 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let B := 1/ε
  let a := t*shiftedLog u v
  let b := t*shiftedLog u w
  have hu0 := (hε.trans_le hu).le
  have hv0 : 0<u+v := by linarith [hv.1]
  have hw0 : 0<u+w := by linarith [hw.1]
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have ht1 : t≤1 := by dsimp [t,d]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB : 0≤B := by dsimp [B]; positivity
  have ha : 0≤a := mul_nonneg ht (shiftedLog_box hε hu hv).1
  have hb : 0≤b := mul_nonneg ht (shiftedLog_box hε hu hw).1
  have haB : a≤B*t := by
    have h := mul_le_mul_of_nonneg_left (shiftedLog_box hε hu hv).2 ht
    dsimp [a,B]; linarith only [h]
  have hbB : b≤B*t := by
    have h := mul_le_mul_of_nonneg_left (shiftedLog_box hε hu hw).2 ht
    dsimp [b,B]; linarith only [h]
  have h3 := actual_kernel_third_error ht ht1 hB hsmall ha hb haB hbB
  dsimp only at h3
  have hEq := shell_actual_kernel_normalized_residual (n := n) hu0 hv0 hw0
  change shiftedActualKernel n u (v,w)=quadraticKernel t a b+fullMeanResidual n a b at hEq
  unfold fullMeanResidual kernelResidual at hEq
  rw [show quadraticKernel t a b+(cubicKernel t a b-quadraticKernel t a b+angularCorrection n a b)=
    cubicKernel t a b+angularCorrection n a b by ring] at hEq
  have hAng : |angularCorrection n a b|≤27*t^4 := by
    let D : ℝ := d*(d+2)*(d+4)*(d+6)
    have hD : 0<D := by dsimp [D]; positivity
    have hDd : d^4≤D := by dsimp [D]; nlinarith [pow_nonneg hd.le 3,sq_nonneg d]
    have h := angularError_bound hn (b-a)
    have h' : |angularError n (b-a)|≤105/(4*D) := by
      dsimp [D,d]
      convert h using 1; ring
    have hF : 0≤zeroAngle a b := Real.sqrt_nonneg _
    have hF1 : zeroAngle a b≤1 := by
      unfold zeroAngle
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [Real.exp_le_one_iff.mpr (show -(2*a)≤0 by linarith),
          Real.exp_le_one_iff.mpr (show -(2*b)≤0 by linarith)]
    unfold angularCorrection
    rw [abs_mul,abs_of_nonneg hF]
    calc
      _ ≤ 1*(105/(4*D)) := mul_le_mul hF1 h' (abs_nonneg _) (by norm_num)
      _ ≤ 105/(4*d^4) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ 27*t^4 := by dsimp [t]; field_simp [hd.ne']; norm_num
  change |shiftedActualKernel n u (v,w)-fullPoly3 t (-(a+b)/2) (b-a)|≤_
  rw [hEq,show cubicKernel t a b+angularCorrection n a b-fullPoly3 t (-(a+b)/2) (b-a)=
    (cubicKernel t a b-fullPoly3 t (-(a+b)/2) (b-a))+angularCorrection n a b by ring]
  refine (abs_add_le _ _).trans ?_
  change |cubicKernel t a b-fullPoly3 t (-(a+b)/2) (b-a)| + |angularCorrection n a b|≤_
  change |cubicKernel t a b-fullPoly3 t (-(a+b)/2) (b-a)|≤_ at h3
  unfold shellThirdConstant
  linarith only [h3,hAng]

#print axioms actual_kernel_third_error_shifted

private theorem window_third_polynomial {u : ℝ} (hu : 0<u) (t : ℝ) :
    let j := fun k : ℕ => ∫ v in u..u+1, relativeLog u v^k
    let T := fun p : ℝ×ℝ => fullPoly3 t (-(t*shiftedLog u p.1+t*shiftedLog u p.2)/2)
      (t*shiftedLog u p.2-t*shiftedLog u p.1)
    Integrable T (VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow) ∧
    (∫ p,T p ∂VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow)=
      1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024) := by
  dsimp only
  let L := shiftedLog u
  let μ := VarianceRadialError.unitWindow
  let j (k : ℕ) := ∫ w, L w^k ∂μ
  let m (a b : ℕ) (p : ℝ×ℝ) := L p.1^a*L p.2^b
  have hI (a b : ℕ) : Integrable (m a b) (μ.prod μ) := by
    simpa only [m,smul_eq_mul] using
      (unitWindow_shiftedLog_integrable hu a).smul_prod (unitWindow_shiftedLog_integrable hu b)
  have hJ (a b : ℕ) : ∫ p,m a b p ∂μ.prod μ = j a*j b :=
    integral_prod_mul (μ := μ) (ν := μ) (fun x => L x^a) (fun x => L x^b)
  have hj0 : j 0=1 := by simp [j,Measure.real,μ]
  let c0 := 1-t/8-15*t^2/128-75*t^3/1024
  let c1 := -t/2+t^2/16+15*t^3/256
  let c2 := 3*t^2/8+5*t^3/64
  let c11 := -t^2/4-7*t^3/32
  let c3 := -7*t^3/48
  let c21 := t^3/16
  let T (p : ℝ×ℝ) := c0+c1*(m 1 0 p+m 0 1 p)+c2*(m 2 0 p+m 0 2 p)+
    c11*m 1 1 p+c3*(m 3 0 p+m 0 3 p)+c21*(m 2 1 p+m 1 2 p)
  have hTeq : (fun p : ℝ×ℝ => fullPoly3 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1))=T := by
    funext p
    dsimp [T,c0,c1,c2,c11,c3,c21,m,fullPoly3]
    simp only [pow_zero,pow_one,mul_one,one_mul]
    ring
  change Integrable (fun p : ℝ×ℝ => fullPoly3 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1)) (μ.prod μ) ∧ _
  rw [hTeq]
  have h0 : Integrable (fun _ : ℝ×ℝ => c0) (μ.prod μ) := integrable_const _
  have h1 := ((hI 1 0).add (hI 0 1)).const_mul c1
  have h2 := ((hI 2 0).add (hI 0 2)).const_mul c2
  have h11 := (hI 1 1).const_mul c11
  have h3 := ((hI 3 0).add (hI 0 3)).const_mul c3
  have h21 := ((hI 2 1).add (hI 1 2)).const_mul c21
  have hT : Integrable T (μ.prod μ) := ((((h0.add h1).add h2).add h11).add h3).add h21
  refine ⟨hT,?_⟩
  change (∫ p,T p ∂μ.prod μ)=_
  have he : (∫ p,T p ∂μ.prod μ)=
      c0+c1*(2*j 1)+c2*(2*j 2)+c11*j 1^2+c3*(2*j 3)+c21*(2*j 1*j 2) := by
    unfold T
    erw [integral_add ((((h0.add h1).add h2).add h11).add h3) h21,
      integral_add (((h0.add h1).add h2).add h11) h3,
      integral_add ((h0.add h1).add h2) h11,
      integral_add (h0.add h1) h2,
      integral_add h0 h1,integral_const,
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
      integral_add (hI 1 0) (hI 0 1),integral_add (hI 2 0) (hI 0 2),
      integral_add (hI 3 0) (hI 0 3),integral_add (hI 2 1) (hI 1 2)]
    simp only [hJ,hj0,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  rw [he]
  have hj (r : ℕ) : j r=∫ w in u..u+1, relativeLog u w^r := unitWindow_shiftedLog_moment u r
  rw [←hj 1,←hj 2,←hj 3]
  unfold c0 c1 c2 c11 c3 c21
  ring

/-- Third-order expansion of the normalized actual pair-distance mean on
positive-volume shells bounded away from the ball. No asymptotic claim is
made at the singular endpoint u=0. -/
theorem shell_normalized_actual_mean_third_taylor {ε : ℝ} (hε : 0<ε) :
    ∃ K>0, ∃ N : ℕ, ∀ n≥N, ∀ u≥ε,
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ => ∫ v in u..u+1, relativeLog u v^k
    let μ := volumeShellMeasure (Space n) u (u+1)
    |innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1))-
      (1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024))|≤K*t^4 := by
  let B := 1/ε
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B+3)
  refine ⟨shellThirdConstant B,by unfold shellThirdConstant; positivity,N,?_⟩
  intro n hn u hu
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  have hd : B+3<(n:ℝ)+1 := by
    have hh : (N:ℝ)≤n := by exact_mod_cast hn
    linarith only [hN,hh]
  have hn2 : 2≤n := by
    by_contra! h
    have hh : (n:ℝ)<2 := by exact_mod_cast h
    linarith only [hd,hh,hB]
  have hsmall : B*t≤1 := by
    dsimp [t]
    rw [show B*(1/((n:ℝ)+1))=B/((n:ℝ)+1) by ring,div_le_one (by positivity)]
    linarith only [hd]
  let T (p : ℝ×ℝ) := fullPoly3 t (-(t*shiftedLog u p.1+t*shiftedLog u p.2)/2)
    (t*shiftedLog u p.2-t*shiftedLog u p.1)
  obtain ⟨hT,hTv⟩ := window_third_polynomial (hε.trans_le hu) t
  have hTk : Integrable T (VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow) := hT
  have hF := shiftedActualKernel_integrable n u
  have hPt : ∀ᵐ p ∂VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow,
      ‖shiftedActualKernel n u p-T p‖ ≤ shellThirdConstant B*t^4 := by
    filter_upwards [unitWindow_prod_mem] with p hp
    rw [Real.norm_eq_abs]
    exact actual_kernel_third_error_shifted hn2 hε hu
      ⟨hp.1.1.le,hp.1.2⟩ ⟨hp.2.1.le,hp.2.2⟩ hsmall
  have h := norm_integral_le_of_norm_le_const hPt
  rw [integral_sub hF hTk,Real.norm_eq_abs] at h
  change |(∫ p,shiftedActualKernel n u p ∂VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow)-
    (∫ p,T p ∂VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow)|≤_ at h
  have he := normalizedActualMean_eq_unitWindow (n := n) (hε.trans_le hu).le
  rw [←he] at h
  change (∫ p,T p ∂VarianceRadialError.unitWindow.prod VarianceRadialError.unitWindow)=_ at hTv
  rw [hTv] at h
  simpa [Measure.real,t] using h

#print axioms window_third_polynomial
#print axioms shell_normalized_actual_mean_third_taylor

end ShellMeanThird
