/- SPDX-License-Identifier: MIT -/
import ShellMeanProduct
import ShellNormalizedSecondTaylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

set_option warningAsError true
noncomputable section
open Set ShellMeanAngular ShellMeanTaylor
namespace ShellMeanRadialDerivative

def zeroAngle (a b : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)

def zeroAngleDeriv (a b : ℝ) : ℝ := -Real.exp (-(2*a))/(2*zeroAngle a b)

def contrastDeriv (a b : ℝ) : ℝ :=
  2*contrast a b*(Real.exp (-(2*a))-Real.exp (-(2*b)))/
    (Real.exp (-(2*a))+Real.exp (-(2*b)))

theorem zeroAngle_pos (a b : ℝ) : 0 < zeroAngle a b := by
  unfold zeroAngle
  exact Real.sqrt_pos.mpr (by positivity)

theorem zeroAngle_hasDerivAt (a b : ℝ) :
    HasDerivAt (fun a => zeroAngle a b) (zeroAngleDeriv a b) a := by
  have hp : 0 < (Real.exp (-(2*a))+Real.exp (-(2*b)))/2 := by positivity
  have hX := (((hasDerivAt_id' a).const_mul 2).neg.exp)
  have hH := (hX.add (hasDerivAt_const a (Real.exp (-(2*b))))).div_const 2
  have h := (Real.hasDerivAt_sqrt hp.ne').comp a hH
  change HasDerivAt (fun a => zeroAngle a b) _ a at h
  apply h.congr_deriv
  change (1/(2*zeroAngle a b))*((Real.exp (-(2*a))*-(2*1)+0)/2) = zeroAngleDeriv a b
  unfold zeroAngleDeriv
  ring

theorem contrast_hasDerivAt (a b : ℝ) :
    HasDerivAt (fun a => contrast a b) (contrastDeriv a b) a := by
  let X := Real.exp (-(2*a))
  let Y := Real.exp (-(2*b))
  have hXY : 0 < X+Y := by dsimp [X,Y]; positivity
  have hX := (((hasDerivAt_id' a).const_mul 2).neg.exp)
  have hN := ((hX.const_mul 4).mul_const Y)
  have hD := ((hX.add (hasDerivAt_const a Y)).pow 2)
  have h := hN.div hD (pow_ne_zero _ hXY.ne')
  change HasDerivAt (fun a => contrast a b) _ a at h
  apply h.congr_deriv
  change (4*(X*-(2*1))*Y*(X+Y)^2-4*X*Y*(2*(X+Y)^1*(X*-(2*1)+0)))/((X+Y)^2)^2 = contrastDeriv a b
  unfold contrastDeriv contrast
  change _ = 2*(4*X*Y/(X+Y)^2)*(X-Y)/(X+Y)
  field_simp [hXY.ne']
  ring

theorem contrastDeriv_bound (a b : ℝ) :
    |contrastDeriv a b|  ≤  4*|a-b| := by
  let X := Real.exp (-(2*a))
  let Y := Real.exp (-(2*b))
  let c := contrast a b
  have hXY : 0 < X+Y := by dsimp [X,Y]; positivity
  obtain ⟨hc0,hc1,hc2⟩ := contrast_bounds a b
  change 0  ≤  c at hc0
  change c  ≤  1 at hc1
  change 1-c  ≤  4*(b-a)^2 at hc2
  have he : ((X-Y)/(X+Y))^2 = 1-c := by
    unfold c contrast
    dsimp only
    change ((X-Y)/(X+Y))^2 = 1-4*X*Y/(X+Y)^2
    field_simp [hXY.ne']
    ring
  have hAbs : |(X-Y)/(X+Y)|  ≤  2*|a-b| := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,he,mul_pow,sq_abs]
    nlinarith only [hc2]
  have he' : contrastDeriv a b = 2*c*((X-Y)/(X+Y)) := by
    unfold contrastDeriv
    ring
  rw [he',abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*c)]
  have h := mul_le_mul (show 2*c  ≤  2 by linarith) hAbs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [h]

/-- Uniform first partial derivative remainder of the normalized radial factor
on the region a,b≥0, a+b ≤ 1/2. -/
theorem zeroAngle_derivative_remainder {a b : ℝ} (ha : 0  ≤  a) (hb : 0  ≤  b)
    (hs : a+b  ≤  1/2) :
    |zeroAngleDeriv a b -(-1/2+a-(a+b)/4)|  ≤  7*(a+b)^2 := by
  let s := a+b
  let F := zeroAngle a b
  let E := Real.exp (-(2*a))
  let Q := (a^2+b^2)/2-s^2/8
  let D := -1/2+a-s/4
  let W := 1-2*a+s/2
  have hs0 : 0  ≤  s := by dsimp [s]; positivity
  have hs1 : s  ≤  1/2 := hs
  have has : a  ≤  s := by dsimp [s]; linarith
  have hQ0 : 0  ≤  Q := by dsimp [Q,s]; nlinarith [sq_nonneg (a-b)]
  have hQ1 : Q  ≤  s^2/2 := by dsimp [Q,s]; nlinarith [mul_nonneg ha hb,sq_nonneg (a+b)]
  have hR := normalized_kernel_remainder a b ha hb
  rw [show 1-(a+b)/2+(a^2+b^2)/2-(a+b)^2/8=1-s/2+Q by dsimp [s,Q]; ring] at hR
  change |F-(1-s/2+Q)|  ≤  2*s^3 at hR
  have hFlinear : |F-(1-s/2)|  ≤  (3/2)*s^2 := by
    rw [show F-(1-s/2) = (F-(1-s/2+Q))+Q by ring]
    calc
      _  ≤  |F-(1-s/2+Q)|+|Q| := abs_add_le _ _
      _  ≤  _ := by
        rw [abs_of_nonneg hQ0]
        nlinarith only [hR,hQ1,mul_le_mul_of_nonneg_right hs1 (sq_nonneg s)]
  have hF0 : 0 < F := zeroAngle_pos a b
  have hFhalf : 1/2  ≤  F := by
    have h := Real.sq_sqrt (show 0 ≤ (Real.exp (-(2*a))+Real.exp (-(2*b)))/2 by positivity)
    change F^2=(Real.exp (-(2*a))+Real.exp (-(2*b)))/2 at h
    have he1 := Real.add_one_le_exp (-(2*a))
    have he2 := Real.add_one_le_exp (-(2*b))
    by_contra! hh
    have hsq := (sq_le_sq₀ hF0.le (by norm_num : (0:ℝ) ≤ 1/2)).mpr hh.le
    dsimp [s] at hs1
    linarith only [h,he1,he2,hs1,hsq]
  have hE : |E-(1-2*a)|  ≤  2*a^2 := by
    have hlo := Real.add_one_le_exp (-(2*a))
    have hhi := (VarianceRadialError.exp_neg_taylor_sq (show 0 ≤ 2*a by positivity)).1
    dsimp [E]
    rw [abs_le]
    constructor <;> nlinarith only [hlo,hhi,sq_nonneg a]
  have hW0 : 0  ≤  W := by dsimp [W]; linarith
  have hW2 : W  ≤  2 := by dsimp [W]; linarith
  have hWS : |(1-s/2)*W-(1-2*a)|  ≤  s^2 := by
    rw [show (1-s/2)*W-(1-2*a)=a*s-s^2/4 by dsimp [W]; ring]
    rw [abs_le]
    constructor <;> nlinarith only [
      mul_nonneg ha hs0,mul_le_mul_of_nonneg_right has hs0,sq_nonneg s]
  have hNum : |F*W-E|  ≤  7*s^2 := by
    rw [show F*W-E=(F-(1-s/2))*W+((1-s/2)*W-(1-2*a))- (E-(1-2*a)) by ring]
    calc
      _  ≤  |(F-(1-s/2))*W+((1-s/2)*W-(1-2*a))|+|E-(1-2*a)| := abs_sub _ _
      _  ≤  |(F-(1-s/2))*W|+|(1-s/2)*W-(1-2*a)|+|E-(1-2*a)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _  ≤  _ := by
        rw [abs_mul,abs_of_nonneg hW0]
        have hh := mul_le_mul hFlinear hW2 hW0 (by positivity : 0 ≤ (3/2:ℝ)*s^2)
        have haa : a^2  ≤  s^2 := pow_le_pow_left₀ ha has 2
        linarith only [hh,hWS,hE,haa,sq_nonneg s]
  have he : zeroAngleDeriv a b-D = (F*W-E)/(2*F) := by
    unfold zeroAngleDeriv
    change -E/(2*F)-D=_
    dsimp [D,W]
    field_simp [hF0.ne']
    ring
  rw [he,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*F)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hmul := mul_le_mul_of_nonneg_left hFhalf (show 0 ≤ 14*s^2 by positivity)
  linarith only [hNum,hmul]

#print axioms zeroAngle_hasDerivAt
#print axioms contrast_hasDerivAt
#print axioms contrastDeriv_bound
#print axioms zeroAngle_derivative_remainder


def cubicFactorDeriv (t c : ℝ) : ℝ :=
  -t/8-30*t^2*c/(128*(1+2*t))-945*t^3*c^2/(1024*(1+2*t)*(1+4*t))

theorem cubicFactor_hasDerivAt (t c : ℝ) :
    HasDerivAt (cubicFactor t) (cubicFactorDeriv t c) c := by
  have h1 := ((hasDerivAt_id' c).const_mul t).div_const 8
  have h2 := (((hasDerivAt_id' c).pow 2).const_mul (15*t^2)).div_const (128*(1+2*t))
  have h3 := (((hasDerivAt_id' c).pow 3).const_mul (315*t^3)).div_const (1024*(1+2*t)*(1+4*t))
  have h := (((hasDerivAt_const c (1:ℝ)).sub h1).sub h2).sub h3
  change HasDerivAt (cubicFactor t) _ c at h
  apply h.congr_deriv
  norm_num [cubicFactorDeriv]
  ring

theorem cubicFactor_bounds_and_derivative {t c : ℝ}
    (ht : 0  ≤  t) (ht1 : t  ≤  1) (hc : 0  ≤  c) (hc1 : c  ≤  1) :
    0  ≤  cubicFactor t c ∧ cubicFactor t c  ≤  1 ∧
    |cubicFactor t c-(1-t/8)|  ≤  t*(1-c)/8+t^2 ∧
    |cubicFactorDeriv t c|  ≤  2*t := by
  have ht2 : t^2  ≤  t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : t^3  ≤  t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have hc2 : c^2  ≤  1 := by simpa using pow_le_pow_left₀ hc hc1 2
  have hc3 : c^3  ≤  1 := by simpa using pow_le_pow_left₀ hc hc1 3
  let A := t*c/8
  let B := 15*t^2*c^2/(128*(1+2*t))
  let C := 315*t^3*c^3/(1024*(1+2*t)*(1+4*t))
  have hA0 : 0  ≤  A := by dsimp [A]; positivity
  have hB0 : 0  ≤  B := by dsimp [B]; positivity
  have hC0 : 0  ≤  C := by dsimp [C]; positivity
  have hA1 : A  ≤  t/8 := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hc1 ht]
  have hB1 : B  ≤  15*t^2/128 := by
    dsimp [B]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc2 (show 0 ≤ 15*t^2 by positivity),pow_nonneg ht 3]
  have hC1 : C  ≤  315*t^3/1024 := by
    dsimp [C]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc3 (show 0 ≤ 315*t^3 by positivity),pow_nonneg ht 4,pow_nonneg ht 5]
  have hBD : 30*t^2*c/(128*(1+2*t))  ≤  30*t^2/128 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 30*t^2 by positivity),pow_nonneg ht 3]
  have hCD : 945*t^3*c^2/(1024*(1+2*t)*(1+4*t))  ≤  945*t^3/1024 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc2 (show 0 ≤ 945*t^3 by positivity),pow_nonneg ht 4,pow_nonneg ht 5]
  have hD0 : 0  ≤  30*t^2*c/(128*(1+2*t)) := by positivity
  have hD1 : 0  ≤  945*t^3*c^2/(1024*(1+2*t)*(1+4*t)) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · change 0 ≤ 1-A-B-C
    linarith
  · change 1-A-B-C ≤ 1
    linarith
  · change |1-A-B-C-(1-t/8)| ≤ t*(1-c)/8+t^2
    have he : 1-A-B-C-(1-t/8)=t*(1-c)/8-B-C := by dsimp [A]; ring
    rw [he,abs_le]
    have h := mul_nonneg ht (sub_nonneg.mpr hc1)
    constructor <;> linarith [h,sq_nonneg t]
  · unfold cubicFactorDeriv
    rw [abs_le]
    constructor <;> linarith

/-- Normalized angular cubic mean kernel in the scaled log radii. -/
def cubicKernel (t a b : ℝ) : ℝ := zeroAngle a b * cubicFactor t (contrast a b)

/-- Its quadratic truncation, in the same scaled coordinates. -/
def quadraticKernel (t a b : ℝ) : ℝ :=
  1-(a+b)/2-t/8+(a^2+b^2)/2-(a+b)^2/8+t*(a+b)/16-15*t^2/128

def kernelResidual (t a b : ℝ) : ℝ := cubicKernel t a b-quadraticKernel t a b

def kernelResidualDeriv (t a b : ℝ) : ℝ :=
  zeroAngleDeriv a b*cubicFactor t (contrast a b) +
    zeroAngle a b*(cubicFactorDeriv t (contrast a b)*contrastDeriv a b) -
    (-1/2+a-(a+b)/4+t/16)

theorem quadraticKernel_hasDerivAt (t a b : ℝ) :
    HasDerivAt (fun a => quadraticKernel t a b) (-1/2+a-(a+b)/4+t/16) a := by
  have hS := (hasDerivAt_id' a).add_const b
  have h1 := ((hasDerivAt_const a (1:ℝ)).sub (hS.div_const 2)).sub_const (t/8)
  have h2 := (((hasDerivAt_id' a).pow 2).add_const (b^2)).div_const 2
  have h3 := (hS.pow 2).div_const 8
  have h4 := (hS.const_mul t).div_const 16
  have h := (((h1.add h2).sub h3).add h4).sub_const (15*t^2/128)
  change HasDerivAt (fun a => quadraticKernel t a b) _ a at h
  apply h.congr_deriv
  norm_num
  ring

theorem kernelResidual_hasDerivAt (t a b : ℝ) :
    HasDerivAt (fun a => kernelResidual t a b) (kernelResidualDeriv t a b) a := by
  have hF := zeroAngle_hasDerivAt a b
  have hA := (cubicFactor_hasDerivAt t (contrast a b)).comp a (contrast_hasDerivAt a b)
  have h := (hF.mul hA).sub (quadraticKernel_hasDerivAt t a b)
  exact h

/-- Partial derivative of the radial-cubic Taylor remainder is quadratic in
the small scaled logarithms and inverse dimension, with explicit constant. -/
theorem kernelResidual_derivative_bound {t a b : ℝ}
    (ht : 0  ≤  t) (ht1 : t  ≤  1) (ha : 0  ≤  a) (hb : 0  ≤  b) (hS : a+b  ≤  1/2) :
    |kernelResidualDeriv t a b|  ≤  12*((a+b)^2+t*(a+b)+t^2) := by
  let s := a+b
  let F := zeroAngle a b
  let Fd := zeroAngleDeriv a b
  let c := contrast a b
  let A := cubicFactor t c
  let Ad := cubicFactorDeriv t c*contrastDeriv a b
  let P := -1/2+a-s/4
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1/2 := hS
  have has : a ≤ s := by dsimp [s]; linarith
  have hbs : b ≤ s := by dsimp [s]; linarith
  have hF0 : 0 < F := zeroAngle_pos a b
  have hF1 : F  ≤  1 := by
    unfold F zeroAngle
    rw [Real.sqrt_le_one]
    have ha' : Real.exp (-(2*a))  ≤  1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hb' : Real.exp (-(2*b))  ≤  1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith
  have hF := zeroAngle_derivative_remainder ha hb hS
  change |Fd-P| ≤ 7*s^2 at hF
  have hc := contrast_bounds a b
  have hA := cubicFactor_bounds_and_derivative ht ht1 hc.1 hc.2.1
  change 0 ≤ A ∧ A ≤ 1 ∧ |A-(1-t/8)| ≤ t*(1-c)/8+t^2 ∧ |cubicFactorDeriv t c| ≤ 2*t at hA
  have hdiff : |a-b|  ≤  s := by rw [abs_le]; dsimp [s]; constructor <;> linarith
  have hcSmall : 1-c ≤ 4*s^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at h
    nlinarith only [hc.2.2,h]
  have hASmall : |A-(1-t/8)|  ≤  s^2/2+t^2 := by
    have hh := mul_le_mul_of_nonneg_left hcSmall ht
    have hh2 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg s)
    linarith only [hh,hh2,hA.2.2.1]
  have hAd : |Ad|  ≤  8*t*s := by
    unfold Ad
    rw [abs_mul]
    have h1 := contrastDeriv_bound a b
    have h2 := mul_le_mul hA.2.2.2 h1 (abs_nonneg _) (by positivity : 0 ≤ 2*t)
    have h3 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 8*t by positivity)
    nlinarith only [h2,h3]
  have hP : |P|  ≤  1 := by
    rw [abs_le]
    dsimp [P]
    constructor <;> linarith
  have hPsmall : |a-s/4|  ≤  s := by rw [abs_le]; constructor <;> linarith
  have h1 : |(Fd-P)*A| ≤ 7*s^2 := by
    rw [abs_mul,abs_of_nonneg hA.1]
    have h := mul_le_mul hF hA.2.1 hA.1 (by positivity : 0 ≤ 7*s^2)
    simpa using h
  have h2 : |P*(A-(1-t/8))| ≤ s^2/2+t^2 := by
    rw [abs_mul]
    have h := mul_le_mul hP hASmall (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have h3 : |(-t/8)*(a-s/4)|  ≤  t*s/8 := by
    rw [abs_mul,abs_of_nonpos (by linarith : -t/8 ≤ 0)]
    have h := mul_le_mul_of_nonneg_left hPsmall (show 0 ≤  -(-t/8) by linarith)
    linarith only [h]
  have h4 : |F*Ad|  ≤  8*t*s := by
    rw [abs_mul,abs_of_pos hF0]
    have h := mul_le_mul hF1 hAd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  change |Fd*A+F*Ad-(P+t/16)|  ≤  12*(s^2+t*s+t^2)
  rw [show Fd*A+F*Ad-(P+t/16) =
    (Fd-P)*A+P*(A-(1-t/8))+(-t/8)*(a-s/4)+F*Ad by dsimp [P]; ring]
  calc
    _  ≤  |(Fd-P)*A+P*(A-(1-t/8))+(-t/8)*(a-s/4)|+|F*Ad| := abs_add_le _ _
    _  ≤  |(Fd-P)*A+P*(A-(1-t/8))|+|(-t/8)*(a-s/4)|+|F*Ad| :=
      add_le_add (abs_add_le _ _) le_rfl
    _  ≤  |(Fd-P)*A|+|P*(A-(1-t/8))|+|(-t/8)*(a-s/4)|+|F*Ad| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _  ≤  _ := by nlinarith only [h1,h2,h3,h4,sq_nonneg s,mul_nonneg ht hs0,sq_nonneg t]

#print axioms cubicFactor_hasDerivAt
#print axioms cubicFactor_bounds_and_derivative
#print axioms kernelResidual_hasDerivAt
#print axioms kernelResidual_derivative_bound


theorem kernelResidual_symm (t a b : ℝ) : kernelResidual t a b = kernelResidual t b a := by
  have hF : zeroAngle a b = zeroAngle b a := by unfold zeroAngle; rw [add_comm]
  have hC : contrast a b = contrast b a := by
    unfold contrast
    dsimp only
    rw [add_comm (Real.exp (-(2*a))) (Real.exp (-(2*b)))]
    ring
  unfold kernelResidual cubicKernel quadraticKernel
  rw [hF,hC]
  ring

theorem kernelResidual_lipschitz_first {t h b a a' : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hh : h ≤ 1/4)
    (hb : b ∈ Icc 0 h) (ha : a ∈ Icc 0 h) (ha' : a' ∈ Icc 0 h) :
    |kernelResidual t a b-kernelResidual t a' b| ≤
      12*(4*h^2+2*t*h+t^2)*|a-a'| := by
  let g (x : ℝ) := kernelResidual t x b
  let I := Icc (0:ℝ) h
  have hdiff (x : ℝ) (_ : x ∈ I) : DifferentiableAt ℝ g x :=
    (kernelResidual_hasDerivAt t x b).differentiableAt
  have hbound (x : ℝ) (hx : x ∈ I) : ‖deriv g x‖ ≤ 12*(4*h^2+2*t*h+t^2) := by
    rw [(kernelResidual_hasDerivAt t x b).deriv,Real.norm_eq_abs]
    have hs0 : 0 ≤ x+b := add_nonneg hx.1 hb.1
    have hsB : x+b ≤ 2*h := by linarith [hx.2,hb.2]
    have h := kernelResidual_derivative_bound ht ht1 hx.1 hb.1 (by linarith only [hsB,hh])
    have h2 := pow_le_pow_left₀ hs0 hsB 2
    have h3 := mul_le_mul_of_nonneg_left hsB ht
    nlinarith only [h,h2,h3]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) ha' ha
  simpa only [g,Real.norm_eq_abs] using h

theorem kernelResidual_lipschitz_box {t h a a' b b' : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hh : h ≤ 1/4)
    (ha : a ∈ Icc 0 h) (ha' : a' ∈ Icc 0 h)
    (hb : b ∈ Icc 0 h) (hb' : b' ∈ Icc 0 h) :
    |kernelResidual t a b-kernelResidual t a' b'| ≤
      12*(4*h^2+2*t*h+t^2)*(|a-a'|+|b-b'|) := by
  have h1 := kernelResidual_lipschitz_first ht ht1 hh hb ha ha'
  have h2 := kernelResidual_lipschitz_first ht ht1 hh ha' hb hb'
  rw [kernelResidual_symm t b a',kernelResidual_symm t b' a'] at h2
  rw [show kernelResidual t a b-kernelResidual t a' b' =
    (kernelResidual t a b-kernelResidual t a' b)+(kernelResidual t a' b-kernelResidual t a' b') by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

/-- The radial mass-coordinate cubic mean Taylor remainder has a uniform
O(t³) Lipschitz constant on any bounded logarithmic window. -/
theorem kernelResidual_lipschitz_scaled_box {t B L L' M M' : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hB : t*B ≤ 1/4)
    (hL : L ∈ Icc 0 B) (hL' : L' ∈ Icc 0 B)
    (hM : M ∈ Icc 0 B) (hM' : M' ∈ Icc 0 B) :
    |kernelResidual t (t*L) (t*M)-kernelResidual t (t*L') (t*M')| ≤
      12*(4*B^2+2*B+1)*t^3*(|L-L'|+|M-M'|) := by
  have hm (x : ℝ) (hx : x ∈ Icc 0 B) : t*x ∈ Icc 0 (t*B) :=
    ⟨mul_nonneg ht hx.1,mul_le_mul_of_nonneg_left hx.2 ht⟩
  have h := kernelResidual_lipschitz_box ht ht1 hB (hm L hL) (hm L' hL') (hm M hM) (hm M' hM')
  rw [show t*L-t*L'=t*(L-L') by ring,show t*M-t*M'=t*(M-M') by ring,abs_mul,abs_mul,abs_of_nonneg ht] at h
  linarith only [h]

def secondMomentResidual (a : ℝ) : ℝ :=
  Real.exp (-(2*a))-(1-2*a+2*a^2)

/-- Exact derivative bound for the radial second-moment Taylor remainder. -/
theorem secondMomentResidual_hasDerivAt (a : ℝ) :
    HasDerivAt secondMomentResidual (-2*(Real.exp (-(2*a))-(1-2*a))) a := by
  have hX := (((hasDerivAt_id' a).const_mul 2).neg.exp)
  have hP := (((hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id' a).const_mul 2)).add
    (((hasDerivAt_id' a).pow 2).const_mul 2))
  have h := hX.sub hP
  change HasDerivAt secondMomentResidual _ a at h
  apply h.congr_deriv
  change Real.exp (-(2*a))*-(2*1)-(0-2*1+2*(2*a^1*1))=_
  ring

theorem secondMomentResidual_derivative_bound {a : ℝ} (ha : 0 ≤ a) :
    |-2*(Real.exp (-(2*a))-(1-2*a))| ≤ 4*a^2 := by
  have hLo := Real.add_one_le_exp (-(2*a))
  have hHi := (VarianceRadialError.exp_neg_taylor_sq (show 0 ≤ 2*a by positivity)).1
  rw [abs_le]
  constructor <;> nlinarith only [hLo,hHi,sq_nonneg a]

/-- O(t³) Lipschitz bound for the actual radial squared-distance-moment
Taylor remainder on a bounded logarithmic window. -/
theorem secondMomentResidual_lipschitz_scaled {t B L M : ℝ} (ht : 0 ≤ t)
    (hL : L ∈ Icc 0 B) (hM : M ∈ Icc 0 B) :
    |secondMomentResidual (t*L)-secondMomentResidual (t*M)| ≤
      4*B^2*t^3*|L-M| := by
  let I := Icc (0:ℝ) (t*B)
  have hdiff (x : ℝ) (_ : x ∈ I) : DifferentiableAt ℝ secondMomentResidual x :=
    (secondMomentResidual_hasDerivAt x).differentiableAt
  have hbound (x : ℝ) (hx : x ∈ I) : ‖deriv secondMomentResidual x‖ ≤ 4*(t*B)^2 := by
    rw [(secondMomentResidual_hasDerivAt x).deriv,Real.norm_eq_abs]
    exact (secondMomentResidual_derivative_bound hx.1).trans
      (by nlinarith only [pow_le_pow_left₀ hx.1 hx.2 2])
  have hm (x : ℝ) (hx : x ∈ Icc 0 B) : t*x ∈ I :=
    ⟨mul_nonneg ht hx.1,mul_le_mul_of_nonneg_left hx.2 ht⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) (hm M hM) (hm L hL)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show t*L-t*M=t*(L-M) by ring,abs_mul,abs_of_nonneg ht] at h
  linarith only [h]

#print axioms kernelResidual_lipschitz_scaled_box
#print axioms secondMomentResidual_hasDerivAt
#print axioms secondMomentResidual_lipschitz_scaled

end ShellMeanRadialDerivative
