/- SPDX-License-Identifier: MIT -/
import ShellMeanThirdDerivativeBounds
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set ShellMeanAngular ShellMeanThird
namespace ShellThirdRadialLipschitz
private theorem abs_mul_diff_le {a a' b b' A B : ℝ}
    (ha : |a|    ≤    A) (hb : |b'|    ≤    B) :
    |a*b-a'*b'|    ≤    A*|b-b'|+B*|a-a'| := by
  rw [show a*b-a'*b'=a*(b-b')+b'*(a-a') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

private theorem sq_diff_bound {a a' s : ℝ} (ha : |a|    ≤    s) (ha' : |a'|    ≤    s) :
    |a^2-a'^2|    ≤    2*s*|a-a'| := by
  rw [show a^2-a'^2=(a-a')*(a+a') by ring,abs_mul]
  have h := (abs_add_le a a').trans (add_le_add ha ha')
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (a-a'))
  linarith only [hh]

private theorem cube_diff_bound {a a' s : ℝ} (ha : |a|    ≤    s) (ha' : |a'|    ≤    s) :
    |a^3-a'^3|    ≤    3*s^2*|a-a'| := by
  have ha2 : a^2    ≤    s^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rwa [sq_abs] at h
  have ha2' : a'^2    ≤    s^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg a') ha' 2
    rwa [sq_abs] at h
  have haa : |a*a'|    ≤    s^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ha ha' (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hh1 := abs_add_le (a^2) (a*a')
  rw [abs_of_nonneg (sq_nonneg a)] at hh1
  have hh2 := abs_add_le (a^2+a*a') (a'^2)
  rw [abs_of_nonneg (sq_nonneg a')] at hh2
  have h3 : |a^2+a*a'+a'^2|    ≤    3*s^2 := by linarith only [ha2,ha2',haa,hh1,hh2]
  rw [show a^3-a'^3=(a-a')*(a^2+a*a'+a'^2) by ring,abs_mul]
  have hh := mul_le_mul_of_nonneg_left h3 (abs_nonneg (a-a'))
  linarith only [hh]

private def f1 (x : ℝ) := x
private def f2 (x y : ℝ) := x^2/2+y^2/4
private def f3 (x y : ℝ) := x^3/6+x*y^2/4
private def a1 (t : ℝ) := -t/8
private def a2 (t : ℝ) := -15*t^2/128
private def a3 (t y : ℝ) := -75*t^3/1024+t*y^2/8

private def polyC (B : ℝ) := 1+B+B^2+B^3

private theorem poly_abs_bounds {t B x y : ℝ}
    (ht : 0    ≤    t) (hB : 0    ≤    B) (hx : |x|    ≤    B*t) (hy : |y|    ≤    B*t) :
    |f1 x|    ≤    polyC B*t ∧ |f2 x y|    ≤    polyC B*t^2 ∧ |f3 x y|    ≤    polyC B*t^3 ∧
      |a1 t|    ≤    polyC B*t ∧ |a2 t|    ≤    polyC B*t^2 ∧ |a3 t y|    ≤    polyC B*t^3 := by
  let C := polyC B
  have hC1 : 1    ≤    C := by unfold C polyC; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
  have hCB : B    ≤    C := by unfold C polyC; nlinarith only [sq_nonneg B,pow_nonneg hB 3]
  have hCB2 : B^2    ≤    C := by unfold C polyC; nlinarith only [hB,pow_nonneg hB 3]
  have hCB3 : B^3    ≤    C := by unfold C polyC; nlinarith only [hB,sq_nonneg B]
  have hCB2' : 1+B^2    ≤    C := by unfold C polyC; nlinarith only [hB,pow_nonneg hB 3]
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [sq_abs] at hx2 hy2
  have hx3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  rw [←abs_pow] at hx3
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact hx.trans (mul_le_mul_of_nonneg_right hCB ht)
  · unfold f2
    rw [abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hCB2 (sq_nonneg t)
    nlinarith only [hx2,hy2,hh,show 0    ≤    B^2*t^2 by positivity]
  · unfold f3
    have hh := abs_add_le (x^3/6) (x*y^2/4)
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),
      abs_of_nonneg (by norm_num : (0:ℝ)    ≤    6),abs_of_nonneg (by norm_num : (0:ℝ)    ≤    4)] at hh
    have hm := mul_le_mul hx hy2 (sq_nonneg y) (show 0    ≤    B*t by positivity)
    have hh' := mul_le_mul_of_nonneg_right hCB3 (pow_nonneg ht 3)
    nlinarith only [hh,hm,hx3,hh',show 0    ≤    B^3*t^3 by positivity]
  · unfold a1
    rw [abs_div,abs_neg,abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ)    ≤    8)]
    have hh := mul_le_mul_of_nonneg_right hC1 ht
    linarith only [hh,ht]
  · unfold a2
    rw [abs_div,show -15*t^2=-(15*t^2) by ring,abs_neg,abs_of_nonneg (by positivity : (0:ℝ)    ≤    15*t^2),
      abs_of_nonneg (by norm_num : (0:ℝ)    ≤    128)]
    have hh := mul_le_mul_of_nonneg_right hC1 (sq_nonneg t)
    linarith only [hh,sq_nonneg t]
  · unfold a3
    have hh := abs_add_le (-75*t^3/1024) (t*y^2/8)
    rw [show -75*t^3/1024=-(75*t^3/1024) by ring,abs_neg,abs_of_nonneg (by positivity : 0    ≤    75*t^3/1024),
      abs_of_nonneg (by positivity : 0    ≤    t*y^2/8)] at hh
    have hm := mul_le_mul_of_nonneg_right hy2 ht
    have hh' := mul_le_mul_of_nonneg_right hCB2' (pow_nonneg ht 3)
    rw [show -75*t^3/1024=-(75*t^3/1024) by ring]
    nlinarith only [hh,hm,hh',pow_nonneg ht 3,show 0    ≤    B^2*t^3 by positivity]

private theorem poly_diff_bounds {t B x x' y y' : ℝ}
    (ht : 0    ≤    t) (hB : 0    ≤    B) (hx : |x|    ≤    B*t) (hx' : |x'|    ≤    B*t)
    (hy : |y|    ≤    B*t) (hy' : |y'|    ≤    B*t) :
    let D := |x-x'|+|y-y'|
    |f1 x-f1 x'|    ≤    polyC B*D ∧
      |f2 x y-f2 x' y'|    ≤    polyC B*t*D ∧
      |f3 x y-f3 x' y'|    ≤    polyC B*t^2*D ∧
      |a3 t y-a3 t y'|    ≤    polyC B*t^2*D := by
  let C := polyC B
  let D := |x-x'|+|y-y'|
  have hC1 : 1    ≤    C := by unfold C polyC; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
  have hCB : B    ≤    C := by unfold C polyC; nlinarith only [sq_nonneg B,pow_nonneg hB 3]
  have hCB2 : B^2    ≤    C := by unfold C polyC; nlinarith only [hB,pow_nonneg hB 3]
  have hD : 0    ≤    D := by dsimp [D]; positivity
  have hxx2 := sq_diff_bound hx hx'
  have hyy2 := sq_diff_bound hy hy'
  have hxx3 := cube_diff_bound hx hx'
  have hy'2 := pow_le_pow_left₀ (abs_nonneg y') hy' 2
  rw [sq_abs] at hy'2
  have hxy := abs_mul_diff_le (a':=x') (b:=y^2) hx (show |y'^2|    ≤    (B*t)^2 by rwa [abs_of_nonneg (sq_nonneg y')])
  have hxy' : |x*y^2-x'*y'^2|    ≤    B*t*(2*(B*t)*|y-y'|)+(B*t)^2*|x-x'| := by
    exact hxy.trans (add_le_add (mul_le_mul_of_nonneg_left hyy2 (by positivity)) le_rfl)
  refine ⟨?_,?_,?_,?_⟩
  · change |x-x'|    ≤    C*D
    have hh := mul_le_mul_of_nonneg_right hC1 hD
    dsimp [D] at *
    linarith only [hh,abs_nonneg (y-y')]
  · unfold f2
    rw [show x^2/2+y^2/4-(x'^2/2+y'^2/4)=(x^2-x'^2)/2+(y^2-y'^2)/4 by ring]
    have hh := abs_add_le ((x^2-x'^2)/2) ((y^2-y'^2)/4)
    rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)    ≤    2),abs_of_nonneg (by norm_num : (0:ℝ)    ≤    4)] at hh
    have hCD := mul_le_mul_of_nonneg_right hCB (show 0    ≤    t*D by positivity)
    dsimp [D] at *
    nlinarith only [hh,hxx2,hyy2,hCD,show 0    ≤    B*t*|y-y'| by positivity]
  · unfold f3
    rw [show x^3/6+x*y^2/4-(x'^3/6+x'*y'^2/4)=(x^3-x'^3)/6+(x*y^2-x'*y'^2)/4 by ring]
    have hh := abs_add_le ((x^3-x'^3)/6) ((x*y^2-x'*y'^2)/4)
    rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)    ≤    6),abs_of_nonneg (by norm_num : (0:ℝ)    ≤    4)] at hh
    have hCD := mul_le_mul_of_nonneg_right hCB2 (show 0    ≤    t^2*D by positivity)
    dsimp [D] at *
    nlinarith only [hh,hxx3,hxy',hCD,show 0    ≤    B^2*t^2*|x-x'| by positivity,
      show 0    ≤    B^2*t^2*|y-y'| by positivity]
  · unfold a3
    rw [show -75*t^3/1024+t*y^2/8-(-75*t^3/1024+t*y'^2/8)=t*(y^2-y'^2)/8 by ring,
      abs_div,abs_mul,abs_of_nonneg ht,abs_of_nonneg (by norm_num : (0:ℝ)    ≤    8)]
    have hh := mul_le_mul_of_nonneg_left hyy2 ht
    have hCD := mul_le_mul_of_nonneg_right hCB (show 0    ≤    t^2*D by positivity)
    dsimp [D] at *
    nlinarith only [hh,hCD,show 0    ≤    B*t^2*|x-x'| by positivity,show 0    ≤    B*t^2*|y-y'| by positivity]

def fullP3 (t x y : ℝ) : ℝ :=
  1+x-t/8 + (x^2/2+y^2/4-15*t^2/128-t*x/8) +
    (x^3/6+x*y^2/4-75*t^3/1024+t*y^2/8-15*t^2*x/128-t*(x^2/2+y^2/4)/8)

private theorem poly_truncation_eq (t x y : ℝ) :
    radialP3 x y*angularP3 t y-fullP3 t x y =
      f1 x*a3 t y+f2 x y*(a2 t+a3 t y)+f3 x y*(a1 t+a2 t+a3 t y) := by
  unfold radialP3 angularP3 fullP3 f1 f2 f3 a1 a2 a3
  ring

theorem poly_truncation_lipschitz {t B x x' y y' : ℝ}
    (ht : 0    ≤    t) (ht1 : t    ≤    1) (hB : 0    ≤    B)
    (hx : |x|    ≤    B*t) (hx' : |x'|    ≤    B*t) (hy : |y|    ≤    B*t) (hy' : |y'|    ≤    B*t) :
    let D := |x-x'|+|y-y'|
    |(radialP3 x y*angularP3 t y-fullP3 t x y)-
      (radialP3 x' y'*angularP3 t y'-fullP3 t x' y')|    ≤    12*(polyC B)^2*t^3*D := by
  let C := polyC B
  let D := |x-x'|+|y-y'|
  have hD : 0    ≤    D := by dsimp [D]; positivity
  have hC : 0    ≤    C := by unfold C polyC; positivity
  have ht2 : t^2    ≤    t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : t^3    ≤    t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  obtain ⟨hf1,hf2,hf3,ha1,ha2,ha3⟩ := poly_abs_bounds ht hB hx hy
  obtain ⟨_,_,_,_,_,ha3'⟩ := poly_abs_bounds ht hB hx' hy'
  obtain ⟨hdf1,hdf2,hdf3,hda3⟩ := poly_diff_bounds ht hB hx hx' hy hy'
  have h1 : |f1 x*a3 t y-f1 x'*a3 t y'|    ≤    2*C^2*t^3*D := by
    have hh := abs_mul_diff_le (a':=f1 x') (b:=a3 t y) hf1 ha3'
    have hh' := mul_le_mul_of_nonneg_left hda3 (show 0    ≤    C*t by positivity)
    have hh'' := mul_le_mul_of_nonneg_left hdf1 (show 0    ≤    C*t^3 by positivity)
    nlinarith only [hh,hh',hh'']
  have hA23 : |a2 t+a3 t y'|    ≤    2*C*t^2 := by
    have hh := mul_le_mul_of_nonneg_left ht3 hC
    linarith only [abs_add_le (a2 t) (a3 t y'),ha2,ha3',hh]
  have hdA23 : |a2 t+a3 t y-(a2 t+a3 t y')|    ≤    2*C*t*D := by
    rw [show a2 t+a3 t y-(a2 t+a3 t y')=a3 t y-a3 t y' by ring]
    have hh := mul_le_mul_of_nonneg_left ht2 (show 0    ≤    C*D by positivity)
    nlinarith only [hda3,hh,show 0    ≤    C*t*D by positivity]
  have h2 : |f2 x y*(a2 t+a3 t y)-f2 x' y'*(a2 t+a3 t y')|    ≤    4*C^2*t^3*D := by
    have hh := abs_mul_diff_le (a':=f2 x' y') (b:=a2 t+a3 t y) hf2 hA23
    have hh' := mul_le_mul_of_nonneg_left hdA23 (show 0    ≤    C*t^2 by positivity)
    have hh'' := mul_le_mul_of_nonneg_left hdf2 (show 0    ≤    2*C*t^2 by positivity)
    nlinarith only [hh,hh',hh'']
  have hA123 : |a1 t+a2 t+a3 t y'|    ≤    3*C*t := by
    have hh := mul_le_mul_of_nonneg_left ht2 hC
    have hh' := mul_le_mul_of_nonneg_left (ht3.trans ht2) hC
    linarith only [abs_add_le (a1 t) (a2 t),abs_add_le (a1 t+a2 t) (a3 t y'),ha1,ha2,ha3',hh,hh']
  have hdA123 : |a1 t+a2 t+a3 t y-(a1 t+a2 t+a3 t y')|    ≤    3*C*D := by
    rw [show a1 t+a2 t+a3 t y-(a1 t+a2 t+a3 t y')=a3 t y-a3 t y' by ring]
    have hh := mul_le_mul_of_nonneg_left (ht2.trans ht1) (show 0    ≤    C*D by positivity)
    nlinarith only [hda3,hh,show 0    ≤    C*D by positivity]
  have h3 : |f3 x y*(a1 t+a2 t+a3 t y)-f3 x' y'*(a1 t+a2 t+a3 t y')|    ≤    6*C^2*t^3*D := by
    have hh := abs_mul_diff_le (a':=f3 x' y') (b:=a1 t+a2 t+a3 t y) hf3 hA123
    have hh' := mul_le_mul_of_nonneg_left hdA123 (show 0    ≤    C*t^3 by positivity)
    have hh'' := mul_le_mul_of_nonneg_left hdf3 (show 0    ≤    3*C*t by positivity)
    nlinarith only [hh,hh',hh'']
  dsimp only
  rw [poly_truncation_eq,poly_truncation_eq]
  rw [show f1 x*a3 t y+f2 x y*(a2 t+a3 t y)+f3 x y*(a1 t+a2 t+a3 t y)-
    (f1 x'*a3 t y'+f2 x' y'*(a2 t+a3 t y')+f3 x' y'*(a1 t+a2 t+a3 t y'))=
    (f1 x*a3 t y-f1 x'*a3 t y')+
    (f2 x y*(a2 t+a3 t y)-f2 x' y'*(a2 t+a3 t y'))+
    (f3 x y*(a1 t+a2 t+a3 t y)-f3 x' y'*(a1 t+a2 t+a3 t y')) by ring]
  have hh := abs_add_le (f1 x*a3 t y-f1 x'*a3 t y') (f2 x y*(a2 t+a3 t y)-f2 x' y'*(a2 t+a3 t y'))
  have hh' := abs_add_le ((f1 x*a3 t y-f1 x'*a3 t y')+(f2 x y*(a2 t+a3 t y)-f2 x' y'*(a2 t+a3 t y')))
    (f3 x y*(a1 t+a2 t+a3 t y)-f3 x' y'*(a1 t+a2 t+a3 t y'))
  change _    ≤    12*C^2*t^3*D
  linarith only [h1,h2,h3,hh,hh']

#print axioms poly_truncation_lipschitz

private theorem radialP3_bound {t B x y : ℝ} (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B)
    (hx : |x|   ≤   B*t) (hy : |y|   ≤   B*t) : |radialP3 x y|   ≤   4*polyC B := by
  let C := polyC B
  have hC1 : 1   ≤   C := by unfold C polyC; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
  have ht2 : t^2   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 2
  have ht3 : t^3   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 3
  obtain ⟨hf1,hf2,hf3,_,_,_⟩ := poly_abs_bounds ht hB hx hy
  have h1 := hf1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (by linarith : 0   ≤   C))
  have h2 := hf2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 (by linarith : 0   ≤   C))
  have h3 := hf3.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht3 (by linarith : 0   ≤   C))
  rw [show radialP3 x y=1+f1 x+f2 x y+f3 x y by unfold radialP3 f1 f2 f3; ring]
  have hh1 := abs_add_le (1:ℝ) (f1 x)
  have hh2 := abs_add_le (1+f1 x) (f2 x y)
  have hh3 := abs_add_le (1+f1 x+f2 x y) (f3 x y)
  rw [abs_one] at hh1
  change _   ≤   4*C
  linarith only [h1,h2,h3,hh1,hh2,hh3,hC1]

private theorem angularP3_bound {t B y : ℝ} (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B)
    (hy : |y|   ≤   B*t) : |angularP3 t y|   ≤   4*polyC B := by
  let C := polyC B
  have hC1 : 1   ≤   C := by unfold C polyC; nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
  have ht2 : t^2   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 2
  have ht3 : t^3   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 3
  obtain ⟨_,_,_,ha1,ha2,ha3⟩ := poly_abs_bounds ht hB (x:=0) (by rw [abs_zero]; positivity) hy
  have h1 := ha1.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (by linarith : 0   ≤   C))
  have h2 := ha2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 (by linarith : 0   ≤   C))
  have h3 := ha3.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht3 (by linarith : 0   ≤   C))
  rw [show angularP3 t y=1+a1 t+a2 t+a3 t y by unfold angularP3 a1 a2 a3; ring]
  have hh1 := abs_add_le (1:ℝ) (a1 t)
  have hh2 := abs_add_le (1+a1 t) (a2 t)
  have hh3 := abs_add_le (1+a1 t+a2 t) (a3 t y)
  rw [abs_one] at hh1
  change _   ≤   4*C
  linarith only [h1,h2,h3,hh1,hh2,hh3,hC1]

private theorem radialP3_lipschitz {t B x x' y y' : ℝ} (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B)
    (hx : |x|   ≤   B*t) (hx' : |x'|   ≤   B*t) (hy : |y|   ≤   B*t) (hy' : |y'|   ≤   B*t) :
    |radialP3 x y-radialP3 x' y'|   ≤   3*polyC B*(|x-x'|+|y-y'|) := by
  let C := polyC B
  let D := |x-x'|+|y-y'|
  have hC : 0   ≤   C := by unfold C polyC; positivity
  have ht2 : t^2   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 2
  obtain ⟨h1,h2,h3,_⟩ := poly_diff_bounds ht hB hx hx' hy hy'
  have hh2 := mul_le_mul_of_nonneg_left ht1 (show 0   ≤   C*D by positivity)
  have hh3 := mul_le_mul_of_nonneg_left ht2 (show 0   ≤   C*D by positivity)
  rw [show radialP3 x y-radialP3 x' y'=(f1 x-f1 x')+(f2 x y-f2 x' y')+(f3 x y-f3 x' y') by
      unfold radialP3 f1 f2 f3; ring]
  have hh := abs_add_le (f1 x-f1 x') (f2 x y-f2 x' y')
  have hh' := abs_add_le ((f1 x-f1 x')+(f2 x y-f2 x' y')) (f3 x y-f3 x' y')
  change _   ≤   3*C*D
  change |f1 x-f1 x'|   ≤   C*D at h1
  change |f2 x y-f2 x' y'|   ≤   C*t*D at h2
  change |f3 x y-f3 x' y'|   ≤   C*t^2*D at h3
  linarith only [h1,h2,h3,hh,hh',hh2,hh3]

private theorem angularP3_lipschitz {t B y y' : ℝ} (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B)
    (hy : |y|   ≤   B*t) (hy' : |y'|   ≤   B*t) :
    |angularP3 t y-angularP3 t y'|   ≤   polyC B*|y-y'| := by
  let C := polyC B
  have hC : 0   ≤   C := by unfold C polyC; positivity
  have ht2 : t^2   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 2
  obtain ⟨_,_,_,h⟩ := poly_diff_bounds ht hB (x:=0) (x':=0)
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) hy hy'
  rw [show angularP3 t y-angularP3 t y'=a3 t y-a3 t y' by unfold angularP3 a3; ring]
  have hh := mul_le_mul_of_nonneg_left ht2 (show 0   ≤   C*|y-y'| by positivity)
  simp only [sub_self,abs_zero,zero_add] at h
  change _   ≤   C*|y-y'|
  change |a3 t y-a3 t y'|   ≤   C*t^2*|y-y'| at h
  linarith only [h,hh]

def fullR3 (t x y : ℝ) := radial x y*angular t y-fullP3 t x y

/-- Explicit positive constant for the full third-order radial/cubic angular
remainder Lipschitz estimate in the scaled variables. -/
def fullLipConstant (B : ℝ) : ℝ :=
  let C := polyC B
  let A0 := 8*B^4+84*B^2+6
  let A1 := 32*B^3+13*B
  let F0 := 11*B^4
  let F1 := 12*B^3
  F0*(C+A1)+(4*C+A0)*F1+4*C*A1+3*C*A0+12*C^2

theorem fullLipConstant_nonneg {B : ℝ} (hB : 0≤B) : 0≤fullLipConstant B := by
  unfold fullLipConstant polyC
  dsimp only
  positivity

theorem fullR3_lipschitz_box {t B x x' y y' : ℝ}
    (ht : 0   ≤   t) (ht1 : t   ≤   1) (hB : 0   ≤   B) (hBt : B*t   ≤   1)
    (hx : x∈Icc (-(B*t)) 0) (hx' : x'∈Icc (-(B*t)) 0)
    (hy : y∈Icc (-(B*t)) (B*t)) (hy' : y'∈Icc (-(B*t)) (B*t)) :
    |fullR3 t x y-fullR3 t x' y'|   ≤   fullLipConstant B*t^3*(|x-x'|+|y-y'|) := by
  let C := polyC B
  let A0 := 8*B^4+84*B^2+6
  let A1 := 32*B^3+13*B
  let F0 := 11*B^4
  let F1 := 12*B^3
  let D := |x-x'|+|y-y'|
  have hD : 0   ≤   D := by dsimp [D]; positivity
  have hC : 0   ≤   C := by dsimp [C,polyC]; positivity
  have hA0 : 0   ≤   A0 := by dsimp [A0]; positivity
  have hA1 : 0   ≤   A1 := by dsimp [A1]; positivity
  have hF0 : 0   ≤   F0 := by dsimp [F0]; positivity
  have hF1 : 0   ≤   F1 := by dsimp [F1]; positivity
  have hxa (z : ℝ) (hz : z∈Icc (-(B*t)) 0) : |z|   ≤   B*t := by
    rw [abs_le]; exact ⟨hz.1,hz.2.trans (by positivity)⟩
  have hya (z : ℝ) (hz : z∈Icc (-(B*t)) (B*t)) : |z|   ≤   B*t := abs_le.mpr hz
  have ht3 : t^3   ≤   1 := by simpa using pow_le_pow_left₀ ht ht1 3
  have ht4 : t^4   ≤   t^3 := pow_le_pow_of_le_one ht ht1 (show 3   ≤   4 by decide)
  have hF_abs : |radialR3 x y|   ≤   F0*t^4 :=
    radialR3_abs ht hB hx.2 ((hxa x hx).trans hBt) ((hya y hy).trans hBt) (hxa x hx) (hya y hy)
  have hA_abs' : |angularR3 t y'|   ≤   A0*t^4 := by
    have h := angularR3_abs ht ht1 hB ((hya y' hy').trans hBt) (hya y' hy')
    dsimp [A0]
    linarith only [h]
  have hF_lip : |radialR3 x y-radialR3 x' y'|   ≤   F1*t^3*D :=
    radialR3_lipschitz_box ht hB hBt hx hx' hy hy'
  have hA_lip : |angularR3 t y-angularR3 t y'|   ≤   A1*t^3*D := by
    exact (angularR3_lipschitz_box ht ht1 hB hBt hy hy').trans
      (mul_le_mul_of_nonneg_left (show |y-y'|   ≤   D by dsimp [D]; linarith [abs_nonneg (x-x')])
        (by positivity))
  have hPF_abs : |radialP3 x y|   ≤   4*C := radialP3_bound ht ht1 hB (hxa x hx) (hya y hy)
  have hPA_abs' : |angularP3 t y'|   ≤   4*C := angularP3_bound ht ht1 hB (hya y' hy')
  have hPF_lip : |radialP3 x y-radialP3 x' y'|   ≤   3*C*D :=
    radialP3_lipschitz ht ht1 hB (hxa x hx) (hxa x' hx') (hya y hy) (hya y' hy')
  have hPA_lip : |angularP3 t y-angularP3 t y'|   ≤   C*D :=
    (angularP3_lipschitz ht ht1 hB (hya y hy) (hya y' hy')).trans
      (mul_le_mul_of_nonneg_left (show |y-y'|   ≤   D by dsimp [D]; linarith [abs_nonneg (x-x')]) hC)
  have hA_bound' : |angular t y'|   ≤   4*C+A0 := by
    have hh := abs_add_le (angularP3 t y') (angularR3 t y')
    rw [show angularP3 t y'+angularR3 t y'=angular t y' by unfold angularR3; ring] at hh
    have h := mul_le_mul_of_nonneg_left (ht4.trans ht3) hA0
    linarith only [hh,hPA_abs',hA_abs',h]
  have hA_lips : |angular t y-angular t y'|   ≤   (C+A1)*D := by
    have hh := abs_add_le (angularP3 t y-angularP3 t y') (angularR3 t y-angularR3 t y')
    rw [show angularP3 t y-angularP3 t y'+(angularR3 t y-angularR3 t y')=
      angular t y-angular t y' by unfold angularR3; ring] at hh
    have h := mul_le_mul_of_nonneg_left ht3 (show 0   ≤   A1*D by positivity)
    linarith only [hh,hPA_lip,hA_lip,h]
  have h1 : |radialR3 x y*angular t y-radialR3 x' y'*angular t y'|   ≤   
      (F0*(C+A1)+(4*C+A0)*F1)*t^3*D := by
    have hh := abs_mul_diff_le (a':=radialR3 x' y') (b:=angular t y) hF_abs hA_bound'
    have hh' := mul_le_mul_of_nonneg_left hA_lips (show 0   ≤   F0*t^4 by positivity)
    have hh'' := mul_le_mul_of_nonneg_left hF_lip (show 0   ≤   4*C+A0 by positivity)
    have hh''' := mul_le_mul_of_nonneg_left ht4 (show 0   ≤   F0*(C+A1)*D by positivity)
    linarith only [hh,hh',hh'',hh''']
  have h2 : |radialP3 x y*angularR3 t y-radialP3 x' y'*angularR3 t y'|   ≤   
      (4*C*A1+3*C*A0)*t^3*D := by
    have hh := abs_mul_diff_le (a':=radialP3 x' y') (b:=angularR3 t y) hPF_abs hA_abs'
    have hh' := mul_le_mul_of_nonneg_left hA_lip (show 0   ≤   4*C by positivity)
    have hh'' := mul_le_mul_of_nonneg_left hPF_lip (show 0   ≤   A0*t^4 by positivity)
    have hh''' := mul_le_mul_of_nonneg_left ht4 (show 0   ≤   3*C*A0*D by positivity)
    linarith only [hh,hh',hh'',hh''']
  have h3 := poly_truncation_lipschitz ht ht1 hB (hxa x hx) (hxa x' hx') (hya y hy) (hya y' hy')
  dsimp only at h3
  change _   ≤   12*C^2*t^3*D at h3
  have hEq (x y : ℝ) : fullR3 t x y=radialR3 x y*angular t y+radialP3 x y*angularR3 t y+
    (radialP3 x y*angularP3 t y-fullP3 t x y) := by unfold fullR3 radialR3 angularR3; ring
  rw [hEq x y,hEq x' y']
  rw [show radialR3 x y*angular t y+radialP3 x y*angularR3 t y+
    (radialP3 x y*angularP3 t y-fullP3 t x y)-
    (radialR3 x' y'*angular t y'+radialP3 x' y'*angularR3 t y'+
      (radialP3 x' y'*angularP3 t y'-fullP3 t x' y'))=
    (radialR3 x y*angular t y-radialR3 x' y'*angular t y')+
    (radialP3 x y*angularR3 t y-radialP3 x' y'*angularR3 t y')+
    ((radialP3 x y*angularP3 t y-fullP3 t x y)-
      (radialP3 x' y'*angularP3 t y'-fullP3 t x' y')) by ring]
  have hh := abs_add_le (radialR3 x y*angular t y-radialR3 x' y'*angular t y')
    (radialP3 x y*angularR3 t y-radialP3 x' y'*angularR3 t y')
  have hh' := abs_add_le ((radialR3 x y*angular t y-radialR3 x' y'*angular t y')+
    (radialP3 x y*angularR3 t y-radialP3 x' y'*angularR3 t y'))
    ((radialP3 x y*angularP3 t y-fullP3 t x y)-
      (radialP3 x' y'*angularP3 t y'-fullP3 t x' y'))
  change _   ≤   (F0*(C+A1)+(4*C+A0)*F1+4*C*A1+3*C*A0+12*C^2)*t^3*D
  linarith only [hh,hh',h1,h2,h3]

#print axioms fullR3_lipschitz_box

end ShellThirdRadialLipschitz
