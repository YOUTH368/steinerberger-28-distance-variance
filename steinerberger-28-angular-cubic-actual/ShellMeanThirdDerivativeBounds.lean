/- SPDX-License-Identifier: MIT -/
import ShellMeanThirdTaylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set ShellMeanAngular ShellMeanThird

namespace ShellThirdRadialLipschitz

def radial (x y : ℝ) : ℝ := Real.exp x*Real.sqrt (Real.cosh y)
def radialP3 (x y : ℝ) : ℝ := 1+x+x^2/2+y^2/4+x^3/6+x*y^2/4
def radialR3 (x y : ℝ) := radial x y-radialP3 x y

def angular (t y : ℝ) : ℝ := cubicFactor t ((Real.cosh y)⁻¹^2)
def angularP3 (t y : ℝ) : ℝ := 1-t/8-15*t^2/128-75*t^3/1024+t*y^2/8
def angularR3 (t y : ℝ) := angular t y-angularP3 t y

theorem radialR3_abs {t B x y : ℝ}
    (ht : 0   ≤   t) (hB : 0   ≤   B) (hx0 : x   ≤   0)
    (hx : |x|   ≤   1) (hy : |y|   ≤   1) (hxB : |x|   ≤   B*t) (hyB : |y|   ≤   B*t) :
    |radialR3 x y|   ≤   11*B^4*t^4 :=
  radial_cubic_error ht hB hx0 hx hy hxB hyB

theorem angularR3_abs {t B y : ℝ}
    (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B) (hy : |y|   ≤   1) (hyB : |y|   ≤   B*t) :
    |angularR3 t y|   ≤   (8*B^4+20*B^2+1+64*B^2+5)*t^4 :=
  angular_cubic_error ht ht1 hB hy hyB

private theorem sinh_cubic_error {y : ℝ} (hy : |y|   ≤   1) :
    |Real.sinh y-y|   ≤   4*|y|^3 := by
  have h := exp_cubic_error hy
  have hm := exp_cubic_error (by simpa only [abs_neg] using hy : |-y|   ≤   1)
  have he : Real.sinh y-y =
      (Real.exp y-(1+y+y^2/2+y^3/6)-
       (Real.exp (-y)-(1+(-y)+(-y)^2/2+(-y)^3/6)))/2+y^3/6 := by
    rw [Real.sinh_eq]
    ring
  have hh1 := abs_sub (Real.exp y-(1+y+y^2/2+y^3/6))
      (Real.exp (-y)-(1+(-y)+(-y)^2/2+(-y)^3/6))
  have hh2 := abs_add_le ((Real.exp y-(1+y+y^2/2+y^3/6)-
       (Real.exp (-y)-(1+(-y)+(-y)^2/2+(-y)^3/6)))/2) (y^3/6)
  rw [←he,abs_div,abs_div,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)   ≤   2),
    abs_of_nonneg (by norm_num : (0:ℝ)   ≤   6)] at hh2
  have h4 : |y|^4   ≤   |y|^3 := pow_le_pow_of_le_one (abs_nonneg y) hy (by decide)
  rw [←abs_pow,abs_of_nonneg (by positivity : 0   ≤   y^4)] at h4
  nlinarith only [h,hm,hh1,hh2,h4,show 0   ≤   |y|^3 by positivity]

private theorem sinh_abs_le {y : ℝ} (hy : |y|   ≤   1) :
    |Real.sinh y|   ≤   5*|y| := by
  have h := sinh_cubic_error hy
  have hh := abs_add_le (Real.sinh y-y) y
  rw [sub_add_cancel] at hh
  have h3 : |y|^3   ≤   |y| := by
    simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg y) hy (show 1  ≤  3 by decide)
  linarith only [h,hh,h3]

private theorem sqrt_cosh_minus_one {y : ℝ} (hy : |y|   ≤   1) :
    |Real.sqrt (Real.cosh y)-1|   ≤   5*y^2 := by
  have h := sqrt_cosh_quadratic_error hy
  have hh := abs_add_le (Real.sqrt (Real.cosh y)-(1+y^2/4)) (y^2/4)
  rw [show Real.sqrt (Real.cosh y)-(1+y^2/4)+y^2/4=Real.sqrt (Real.cosh y)-1 by ring,
    abs_of_nonneg (by positivity : 0   ≤   y^2/4)] at hh
  have hy2 : y^2   ≤   1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hy4 : y^4   ≤   y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  nlinarith only [h,hh,hy4,sq_nonneg y]

private theorem sqrt_cosh_ge_one (y : ℝ) : 1   ≤   Real.sqrt (Real.cosh y) := by
  have h := Real.one_le_cosh y
  have hh := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_one] at hh

theorem sinh_div_sqrt_cosh_error {y : ℝ} (hy : |y|   ≤   1) :
    |Real.sinh y/Real.sqrt (Real.cosh y)-y|   ≤   9*|y|^3 := by
  let s := Real.sqrt (Real.cosh y)
  have hs : 1   ≤   s := sqrt_cosh_ge_one y
  have hs0 : 0<s := by linarith
  change |Real.sinh y/s-y|   ≤   _
  rw [show Real.sinh y/s-y=(Real.sinh y-y-y*(s-1))/s by field_simp [hs0.ne']; ring,
    abs_div,abs_of_pos hs0]
  have hh := abs_sub (Real.sinh y-y) (y*(s-1))
  rw [abs_mul] at hh
  have h1 := sinh_cubic_error hy
  have h2 : |s-1|   ≤   5*y^2 := sqrt_cosh_minus_one hy
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
  have he : |y| *y^2=|y|^3 := by rw [←sq_abs]; ring
  rw [show |y| *(5*y^2)=5*|y|^3 by nlinarith only [he]] at h3
  exact (div_le_self (abs_nonneg _) hs).trans (by linarith only [hh,h1,h3])

theorem radialR3_hasDerivAt_x (x y : ℝ) :
    HasDerivAt (fun w => radialR3 w y)
      (radial x y-(1+x+x^2/2+y^2/4)) x := by
  have hF := (Real.hasDerivAt_exp x).mul_const (Real.sqrt (Real.cosh y))
  have hP1 := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)
  have hP2 := (hP1.add (((hasDerivAt_id' x).pow 2).div_const 2)).add_const (y^2/4)
  have hP3 := (hP2.add (((hasDerivAt_id' x).pow 3).div_const 6)).add
    (((hasDerivAt_id' x).mul_const (y^2)).div_const 4)
  have h := hF.sub hP3
  change HasDerivAt (fun w => radialR3 w y) _ x at h
  apply h.congr_deriv
  unfold radial
  change Real.exp x*Real.sqrt (Real.cosh y)-
    (0+1+2*x^1*1/2+3*x^2*1/6+1*y^2/4)=_
  ring

theorem radialR3_hasDerivAt_y (x y : ℝ) :
    HasDerivAt (radialR3 x)
      ((Real.exp x*(Real.sinh y/Real.sqrt (Real.cosh y))-(1+x)*y)/2) y := by
  have hc := Real.cosh_pos y
  have hF := ((Real.hasDerivAt_cosh y).sqrt hc.ne').const_mul (Real.exp x)
  have hP2 := (hasDerivAt_const y (1+x+x^2/2)).add (((hasDerivAt_id' y).pow 2).div_const 4)
  have hP3 := (hP2.add_const (x^3/6)).add
    ((((hasDerivAt_id' y).pow 2).const_mul x).div_const 4)
  have h := hF.sub hP3
  change HasDerivAt (radialR3 x) _ y at h
  apply h.congr_deriv
  have hs := Real.sqrt_pos.mpr hc
  change Real.exp x*(Real.sinh y/(2*Real.sqrt (Real.cosh y)))-
    (0+2*y^1*1/4+x*(2*y^1*1)/4)=_
  field_simp [hs.ne']
  ring

theorem radialR3_deriv_x_bound {t B x y : ℝ}
    (ht : 0   ≤   t) (hB : 0   ≤   B) (hBt : B*t   ≤   1) (hx0 : x   ≤   0)
    (hxB : |x|   ≤   B*t) (hyB : |y|   ≤   B*t) :
    |deriv (fun w => radialR3 w y) x|   ≤   12*B^3*t^3 := by
  rw [(radialR3_hasDerivAt_x x y).deriv]
  have h := radialR3_abs ht hB hx0 (hxB.trans hBt) (hyB.trans hBt) hxB hyB
  change |radial x y-radialP3 x y|   ≤   _ at h
  have hh := abs_add_le (radial x y-radialP3 x y) (x^3/6+x*y^2/4)
  rw [show radial x y-radialP3 x y+(x^3/6+x*y^2/4)=
    radial x y-(1+x+x^2/2+y^2/4) by unfold radialP3; ring] at hh
  have h2 := pow_le_pow_left₀ (abs_nonneg y) hyB 2
  have h3 := pow_le_pow_left₀ (abs_nonneg x) hxB 3
  rw [sq_abs] at h2
  rw [←abs_pow] at h3
  have hh' := abs_add_le (x^3/6) (x*y^2/4)
  rw [abs_div,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),
    abs_of_nonneg (by norm_num : (0:ℝ)   ≤   6),abs_of_nonneg (by norm_num : (0:ℝ)   ≤   4)] at hh'
  have hm := mul_le_mul hxB h2 (sq_nonneg y) (show 0   ≤   B*t by positivity)
  have hBt4 : B^4*t^4   ≤   B^3*t^3 := by
    have h' := mul_le_mul_of_nonneg_right hBt (show 0   ≤   B^3*t^3 by positivity)
    nlinarith only [h']
  nlinarith only [h,hh,hh',h3,hm,hBt4,show 0   ≤   B^3*t^3 by positivity]

theorem radialR3_deriv_y_bound {t B x y : ℝ}
    (ht : 0   ≤   t) (hB : 0   ≤   B) (hBt : B*t   ≤   1) (hx0 : x   ≤   0)
    (hxB : |x|   ≤   B*t) (hyB : |y|   ≤   B*t) :
    |deriv (radialR3 x) y|   ≤   5*B^3*t^3 := by
  rw [(radialR3_hasDerivAt_y x y).deriv,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)   ≤   2)]
  have h1 := sinh_div_sqrt_cosh_error (hyB.trans hBt)
  have h2 := Real.abs_exp_sub_one_sub_id_le (hxB.trans hBt)
  have hE : Real.exp x   ≤   1 := Real.exp_le_one_iff.mpr hx0
  have hh := abs_add_le
    (Real.exp x*(Real.sinh y/Real.sqrt (Real.cosh y)-y))
    (y*(Real.exp x-1-x))
  rw [show Real.exp x*(Real.sinh y/Real.sqrt (Real.cosh y)-y)+y*(Real.exp x-1-x)=
      Real.exp x*(Real.sinh y/Real.sqrt (Real.cosh y))-(1+x)*y by ring,
    abs_mul,abs_mul,abs_of_pos (Real.exp_pos x)] at hh
  have h3 := mul_le_mul hE h1 (abs_nonneg _) (by norm_num : (0:ℝ)   ≤   1)
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hxB 2
  have hy3 := pow_le_pow_left₀ (abs_nonneg y) hyB 3
  rw [sq_abs] at hx2
  have h4 := mul_le_mul hyB (h2.trans hx2) (abs_nonneg _) (show 0   ≤   B*t by positivity)
  nlinarith only [hh,h3,h4,hy3]

#print axioms sinh_div_sqrt_cosh_error
#print axioms radialR3_hasDerivAt_x
#print axioms radialR3_hasDerivAt_y
#print axioms radialR3_deriv_x_bound
#print axioms radialR3_deriv_y_bound

def c (y : ℝ) : ℝ := (Real.cosh y)⁻¹^2
def dc (y : ℝ) : ℝ := -2*Real.sinh y/(Real.cosh y)^3

theorem c_bounds (y : ℝ) : 0   ≤   c y ∧ c y   ≤   1 := by
  have hs : 1   ≤   Real.cosh y := Real.one_le_cosh y
  have hh : (Real.cosh y)⁻¹   ≤   1 := inv_le_one_of_one_le₀ hs
  unfold c
  exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos y).le) hh 2⟩

theorem c_hasDerivAt (y : ℝ) : HasDerivAt c (dc y) y := by
  have hp := (Real.cosh_pos y).ne'
  have h := ((Real.hasDerivAt_cosh y).inv hp).pow 2
  change HasDerivAt c _ y at h
  apply h.congr_deriv
  unfold dc
  change 2*((Real.cosh y)⁻¹)^1*(-Real.sinh y/(Real.cosh y)^2)=_
  field_simp [hp]

theorem dc_abs_bound {y : ℝ} (hy : |y|   ≤   1) : |dc y|   ≤   10*|y| := by
  have hc : 1   ≤   (Real.cosh y)^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)  ≤  1) (Real.one_le_cosh y) 3
  have hc0 : 0<(Real.cosh y)^3 := by positivity
  unfold dc
  rw [abs_div,abs_of_pos hc0,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)  ≤  0)]
  exact (div_le_self (by positivity) hc).trans (by linarith only [sinh_abs_le hy])

theorem dc_linear_error {y : ℝ} (hy : |y|   ≤   1) : |dc y+2*y|   ≤   256*|y|^3 := by
  let C := Real.cosh y
  have hC : 1   ≤   C := Real.one_le_cosh y
  have hC0 : 0<C := Real.cosh_pos _
  have hy2 : y^2   ≤   1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hy4 : y^4   ≤   y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have hCq : |C-(1+y^2/2)|   ≤   3*y^4 := cosh_quadratic_error hy
  have hC5 : C  ≤  5 := by linarith [(abs_le.mp hCq).2]
  have hCminus : C-1  ≤  4*y^2 := by nlinarith only [(abs_le.mp hCq).2,hy4,sq_nonneg y]
  have hC2 : C^2  ≤  25 := by
    have hh := pow_le_pow_left₀ hC0.le hC5 2
    norm_num at hh; exact hh
  have hC3 : C^3-1  ≤  124*y^2 := by
    have hh := mul_le_mul hCminus (show C^2+C+1  ≤  31 by linarith)
      (show 0  ≤  C^2+C+1 by positivity) (show 0  ≤  4*y^2 by positivity)
    nlinarith only [hh]
  have hC3' : 1  ≤  C^3 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ)  ≤  1) hC 3
  have hC30 : 0<C^3 := by positivity
  unfold dc
  change |-2*Real.sinh y/C^3+2*y|  ≤  _
  rw [show -2*Real.sinh y/C^3+2*y=2*((y-Real.sinh y)+y*(C^3-1))/C^3 by field_simp [hC0.ne']; ring,
    abs_div,abs_of_pos hC30,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
  have h1 := sinh_cubic_error hy
  have hh := abs_add_le (y-Real.sinh y) (y*(C^3-1))
  rw [abs_sub_comm,abs_mul,abs_of_nonneg (sub_nonneg.mpr hC3')] at hh
  have h2 := mul_le_mul_of_nonneg_left hC3 (abs_nonneg y)
  have he : |y| *y^2=|y|^3 := by rw [←sq_abs]; ring
  rw [show |y| *(124*y^2)=124*|y|^3 by linarith only [he]] at h2
  exact (div_le_self (by positivity) hC3').trans (by linarith only [hh,h1,h2])

theorem angularR3_hasDerivAt (t y : ℝ) (_ht : 0   ≤   t) :
    HasDerivAt (angularR3 t)
      (-(t/8)*(dc y+2*y)-30*t^2*c y*dc y/(128*(1+2*t))-
        945*t^3*(c y)^2*dc y/(1024*(1+2*t)*(1+4*t))) y := by
  have hc := c_hasDerivAt y
  have h1 := (hc.const_mul t).div_const 8
  have h2 := ((hc.pow 2).const_mul (15*t^2)).div_const (128*(1+2*t))
  have h3 := ((hc.pow 3).const_mul (315*t^3)).div_const (1024*(1+2*t)*(1+4*t))
  have hA := ((h1.const_sub 1).sub h2).sub h3
  have hP := (hasDerivAt_const y (1-t/8-15*t^2/128-75*t^3/1024)).add
    ((((hasDerivAt_id' y).pow 2).const_mul t).div_const 8)
  have h := hA.sub hP
  change HasDerivAt (angularR3 t) _ y at h
  apply h.congr_deriv
  change -(t*dc y/8)-(15*t^2*(2*(c y)^1*dc y)/(128*(1+2*t)))-
    (315*t^3*(3*(c y)^2*dc y)/(1024*(1+2*t)*(1+4*t)))-
    (0+t*(2*y^1*1)/8)=_
  ring

theorem angularR3_derivative_bound {t B y : ℝ}
    (ht : 0  ≤  t) (ht1 : t  ≤  1) (hB : 0  ≤  B) (hBt : B*t  ≤  1) (hyB : |y|  ≤  B*t) :
    |deriv (angularR3 t) y|  ≤  (32*B^3+13*B)*t^3 := by
  rw [(angularR3_hasDerivAt t y ht).deriv]
  let c0 := c y
  let d0 := dc y
  have hc0 : 0  ≤  c0 := (c_bounds y).1
  have hc1 : c0  ≤  1 := (c_bounds y).2
  have hc2 : c0^2  ≤  1 := by simpa using pow_le_pow_left₀ hc0 hc1 2
  have hdc : |d0|  ≤  10*|y| := dc_abs_bound (hyB.trans hBt)
  have hdc' : |d0+2*y|  ≤  256*|y|^3 := dc_linear_error (hyB.trans hBt)
  have hy3 := pow_le_pow_left₀ (abs_nonneg y) hyB 3
  have ht4 : t^4  ≤  t^3 := pow_le_pow_of_le_one ht ht1 (show 3  ≤  4 by decide)
  have hd1 : 0<128*(1+2*t) := by positivity
  have hd2 : 0<1024*(1+2*t)*(1+4*t) := by positivity
  have h1 : |-(t/8)*(d0+2*y)|  ≤  32*B^3*t^3 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0  ≤  t/8)]
    have hh := mul_le_mul_of_nonneg_left hdc' (show 0  ≤  t/8 by positivity)
    have hh' := mul_le_mul_of_nonneg_left hy3 (show 0  ≤  32*t by positivity)
    have hh'' := mul_le_mul_of_nonneg_left ht4 (show 0  ≤  32*B^3 by positivity)
    nlinarith only [hh,hh',hh'']
  have h2 : |30*t^2*c0*d0/(128*(1+2*t))|  ≤  3*B*t^3 := by
    rw [abs_div,abs_of_pos hd1,abs_mul,abs_mul,abs_of_nonneg hc0,
      abs_of_nonneg (by positivity : 0  ≤  30*t^2)]
    have hh : c0*|d0|  ≤  10*(B*t) := by
      have hh := mul_le_mul hc1 hdc (abs_nonneg _) (by norm_num : (0:ℝ)  ≤  1)
      linarith only [hh,hyB]
    apply (div_le_iff₀ hd1).mpr
    have hh' := mul_le_mul_of_nonneg_left hh (show 0  ≤  30*t^2 by positivity)
    nlinarith only [hh',show 0  ≤  B*t^3 by positivity,show 0  ≤  B*t^4 by positivity]
  have h3 : |945*t^3*c0^2*d0/(1024*(1+2*t)*(1+4*t))|  ≤  10*B*t^3 := by
    rw [abs_div,abs_of_pos hd2,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg c0),
      abs_of_nonneg (by positivity : 0  ≤  945*t^3)]
    have hh : c0^2*|d0|  ≤  10*(B*t) := by
      have hh := mul_le_mul hc2 hdc (abs_nonneg _) (by norm_num : (0:ℝ)  ≤  1)
      linarith only [hh,hyB]
    apply (div_le_iff₀ hd2).mpr
    have hh' := mul_le_mul_of_nonneg_left hh (show 0  ≤  945*t^3 by positivity)
    have hB4 := mul_le_mul_of_nonneg_left ht4 hB
    nlinarith only [hh',hB4,show 0  ≤  B*t^3 by positivity,show 0  ≤  B*t^4 by positivity,
      show 0  ≤  B*t^5 by positivity]
  change |-(t/8)*(d0+2*y)-30*t^2*c0*d0/(128*(1+2*t))-
        945*t^3*c0^2*d0/(1024*(1+2*t)*(1+4*t))|  ≤  _
  have hh1 := abs_sub (-(t/8)*(d0+2*y)) (30*t^2*c0*d0/(128*(1+2*t)))
  have hh2 := abs_sub (-(t/8)*(d0+2*y)-30*t^2*c0*d0/(128*(1+2*t)))
    (945*t^3*c0^2*d0/(1024*(1+2*t)*(1+4*t)))
  linarith only [h1,h2,h3,hh1,hh2]

#print axioms c_hasDerivAt
#print axioms dc_abs_bound
#print axioms dc_linear_error
#print axioms angularR3_hasDerivAt
#print axioms angularR3_derivative_bound

theorem radialR3_lipschitz_box {t B x x' y y' : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hBt : B*t ≤ 1)
    (hx : x∈Icc (-(B*t)) 0) (hx' : x'∈Icc (-(B*t)) 0)
    (hy : y∈Icc (-(B*t)) (B*t)) (hy' : y'∈Icc (-(B*t)) (B*t)) :
    |radialR3 x y-radialR3 x' y'| ≤ 
      12*B^3*t^3*(|x-x'|+|y-y'|) := by
  have hxa (z : ℝ) (hz : z∈Icc (-(B*t)) 0) : |z| ≤ B*t := by
    rw [abs_le]; exact ⟨hz.1,hz.2.trans (by positivity)⟩
  have hya (z : ℝ) (hz : z∈Icc (-(B*t)) (B*t)) : |z| ≤ B*t := abs_le.mpr hz
  have hdx (z : ℝ) (hz : z∈Icc (-(B*t)) 0) : ‖deriv (fun w=>radialR3 w y) z‖ ≤ 12*B^3*t^3 := by
    rw [Real.norm_eq_abs]
    exact radialR3_deriv_x_bound ht hB hBt hz.2 (hxa z hz) (hya y hy)
  have hdy (z : ℝ) (hz : z∈Icc (-(B*t)) (B*t)) : ‖deriv (radialR3 x') z‖ ≤ 12*B^3*t^3 := by
    rw [Real.norm_eq_abs]
    exact (radialR3_deriv_y_bound ht hB hBt hx'.2 (hxa x' hx') (hya z hz)).trans
      (by nlinarith only [show 0 ≤ B^3*t^3 by positivity])
  have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _=> (radialR3_hasDerivAt_x z y).differentiableAt) hdx (convex_Icc _ _) hx' hx
  have h2 := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _=> (radialR3_hasDerivAt_y x' z).differentiableAt) hdy (convex_Icc _ _) hy' hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h1 h2
  have hh := abs_sub_le (radialR3 x y) (radialR3 x' y) (radialR3 x' y')
  linarith only [h1,h2,hh]

theorem angularR3_lipschitz_box {t B y y' : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hB : 0 ≤ B) (hBt : B*t ≤ 1)
    (hy : y∈Icc (-(B*t)) (B*t)) (hy' : y'∈Icc (-(B*t)) (B*t)) :
    |angularR3 t y-angularR3 t y'| ≤ 
      (32*B^3+13*B)*t^3*|y-y'| := by
  have hdy (z : ℝ) (hz : z∈Icc (-(B*t)) (B*t)) : ‖deriv (angularR3 t) z‖ ≤ 
      (32*B^3+13*B)*t^3 := by
    rw [Real.norm_eq_abs]
    exact angularR3_derivative_bound ht ht1 hB hBt (abs_le.mpr hz)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _=> (angularR3_hasDerivAt t z ht).differentiableAt) hdy (convex_Icc _ _) hy' hy
  simpa only [Real.norm_eq_abs] using h

#print axioms radialR3_lipschitz_box
#print axioms angularR3_lipschitz_box

end ShellThirdRadialLipschitz
