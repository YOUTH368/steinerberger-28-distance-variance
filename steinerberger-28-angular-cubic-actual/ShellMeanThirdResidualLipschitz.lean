/- SPDX-License-Identifier: MIT -/
import ShellMeanThirdPolynomialLipschitz
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set ShellMeanAngular ShellMeanThird
namespace ShellThirdRadialLipschitz
open VarianceRadialError ShellMeanWindow ShellMeanRadialDerivative

/-- The cubic coefficient of the true logarithmic-radial-angular mean
polynomial, before averaging the two independent log variables. -/
def cubicLogCoeff (L M : ℝ) : ℝ :=
  -(7/48)*(L^3+M^3)+(1/16)*(L^2*M+L*M^2)+
    (5/64)*(L^2+M^2)-(7/32)*(L*M)+(15/256)*(L+M)-75/1024

def meanThirdMomentCoeff (j k m : ℝ) : ℝ :=
  -7*m/24+j*k/8+5*k/32-7*j^2/32+15*j/128-75/1024

theorem cubicLogCoeff_integrable_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (L : α→ℝ)
    (hI1 : Integrable L μ) (hI2 : Integrable (fun w=>L w^2) μ)
    (hI3 : Integrable (fun w=>L w^3) μ) :
    Integrable (fun p : α×α => cubicLogCoeff (L p.1) (L p.2)) (μ.prod μ) ∧
      (∫ p : α×α,cubicLogCoeff (L p.1) (L p.2) ∂μ.prod μ)=
      meanThirdMomentCoeff (∫ w,L w ∂μ) (∫ w,L w^2 ∂μ) (∫ w,L w^3 ∂μ) := by
  let j (k : ℕ) := ∫ w,L w^k ∂μ
  let m (a b : ℕ) (p : α×α) := L p.1^a*L p.2^b
  have hi (a : ℕ) (ha : a  ≤  3) : Integrable (fun w=>L w^a) μ := by
    rcases (show a=0∨a=1∨a=2∨a=3 by omega) with rfl|rfl|rfl|rfl
    · simp
    · simpa using hI1
    · exact hI2
    · exact hI3
  have hI (a b : ℕ) (ha : a  ≤  3) (hb : b  ≤  3) : Integrable (m a b) (μ.prod μ) := by
    simpa only [m,smul_eq_mul] using (hi a ha).smul_prod (hi b hb)
  have hJ (a b : ℕ) : ∫ p,m a b p ∂μ.prod μ = j a*j b :=
    integral_prod_mul (μ:=μ) (ν:=μ) (fun x=>L x^a) (fun x=>L x^b)
  have hj0 : j 0=1 := by simp [j,Measure.real]
  have hj1 : j 1=∫ w,L w ∂μ := by simp [j]
  let P (p : α×α) :=
    (-(7/48):ℝ)*(m 3 0 p+m 0 3 p)+(1/16)*(m 2 1 p+m 1 2 p)+
      (5/64)*(m 2 0 p+m 0 2 p)-(7/32)*(m 1 1 p)+(15/256)*(m 1 0 p+m 0 1 p)-75/1024
  have hEq : (fun p : α×α => cubicLogCoeff (L p.1) (L p.2))=P := by
    funext p; dsimp [P,m,cubicLogCoeff]; simp only [pow_zero,pow_one,mul_one,one_mul]
  rw [hEq]
  have h30 := ((hI 3 0 (by decide) (by decide)).add (hI 0 3 (by decide) (by decide))).const_mul (-(7/48):ℝ)
  have h21 := ((hI 2 1 (by decide) (by decide)).add (hI 1 2 (by decide) (by decide))).const_mul (1/16:ℝ)
  have h20 := ((hI 2 0 (by decide) (by decide)).add (hI 0 2 (by decide) (by decide))).const_mul (5/64:ℝ)
  have h11 := (hI 1 1 (by decide) (by decide)).const_mul (7/32:ℝ)
  have h10 := ((hI 1 0 (by decide) (by decide)).add (hI 0 1 (by decide) (by decide))).const_mul (15/256:ℝ)
  have hP : Integrable P (μ.prod μ) :=
    ((((h30.add h21).add h20).sub h11).add h10).sub (integrable_const _)
  refine ⟨hP,?_⟩
  unfold P meanThirdMomentCoeff
  erw [integral_sub ((((h30.add h21).add h20).sub h11).add h10) (integrable_const _),
    integral_add (((h30.add h21).add h20).sub h11) h10,
    integral_sub ((h30.add h21).add h20) h11,
    integral_add (h30.add h21) h20,integral_add h30 h21,
    integral_const,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add (hI 3 0 (by decide) (by decide)) (hI 0 3 (by decide) (by decide)),
    integral_add (hI 2 1 (by decide) (by decide)) (hI 1 2 (by decide) (by decide)),
    integral_add (hI 2 0 (by decide) (by decide)) (hI 0 2 (by decide) (by decide)),
    integral_add (hI 1 0 (by decide) (by decide)) (hI 0 1 (by decide) (by decide))]
  simp only [hJ,hj0,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rw [←hj1]
  change _=-7*j 3/24+j 1*j 2/8+5*j 2/32-7*j 1^2/32+15*j 1/128-75/1024
  ring

theorem fullP3_eq_quadratic_add (t L M : ℝ) :
    fullP3 t (-(t*L+t*M)/2) (t*M-t*L)=
      quadraticKernel t (t*L) (t*M)+t^3*cubicLogCoeff L M := by
  unfold fullP3 quadraticKernel cubicLogCoeff
  ring

theorem cubicKernel_eq_radial_angular (t a b : ℝ) :
    cubicKernel t a b=radial (-(a+b)/2) (b-a)*angular t (b-a) := by
  let x := -(a+b)/2
  let y := b-a
  have hFid : zeroAngle a b=radial x y := by
    unfold zeroAngle radial
    have he : (Real.exp (-(2*a))+Real.exp (-(2*b)))/2=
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
  have hAid : cubicFactor t (contrast a b)=angular t y := by
    unfold angular
    rw [VarianceRadialError.contrast_eq_exp_ratio_sq,VarianceRadialError.ratio_exp_eq_inv_cosh]
    congr 3
    dsimp [y]; ring
  unfold cubicKernel
  rw [hFid,hAid]

theorem fullR3_lipschitz_logs {t B L M L' M' : ℝ}
    (ht : 0  ≤  t) (ht1 : t  ≤  1) (hB : 0  ≤  B) (hBt : t*B  ≤  1)
    (hL : L∈Icc 0 B) (hM : M∈Icc 0 B) (hL' : L'∈Icc 0 B) (hM' : M'∈Icc 0 B) :
    |fullR3 t (-(t*L+t*M)/2) (t*M-t*L)-
      fullR3 t (-(t*L'+t*M')/2) (t*M'-t*L')|  ≤  
      2*fullLipConstant B*t^4*(|L-L'|+|M-M'|) := by
  have hx (a b : ℝ) (ha : a∈Icc 0 B) (hb : b∈Icc 0 B) :
      -(t*a+t*b)/2∈Icc (-(B*t)) 0 := by
    refine ⟨?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left ha.2 ht,mul_le_mul_of_nonneg_left hb.2 ht]
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg (mul_nonneg ht ha.1) (mul_nonneg ht hb.1))) (by norm_num)
  have hy (a b : ℝ) (ha : a∈Icc 0 B) (hb : b∈Icc 0 B) :
      t*b-t*a∈Icc (-(B*t)) (B*t) :=
    ⟨by nlinarith only [mul_nonneg ht hb.1,mul_le_mul_of_nonneg_left ha.2 ht],
      by nlinarith only [mul_nonneg ht ha.1,mul_le_mul_of_nonneg_left hb.2 ht]⟩
  have h := fullR3_lipschitz_box ht ht1 hB (by linarith only [hBt])
    (hx L M hL hM) (hx L' M' hL' hM') (hy L M hL hM) (hy L' M' hL' hM')
  have hdx : |-(t*L+t*M)/2-(-(t*L'+t*M')/2)|  ≤  t/2*(|L-L'|+|M-M'|) := by
    rw [show -(t*L+t*M)/2-(-(t*L'+t*M')/2)=-(t/2*((L-L')+(M-M'))) by ring,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0  ≤  t/2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  have hdy : |t*M-t*L-(t*M'-t*L')|  ≤  t*(|L-L'|+|M-M'|) := by
    rw [show t*M-t*L-(t*M'-t*L')=t*((M-M')-(L-L')) by ring,abs_mul,abs_of_nonneg ht]
    have hh := abs_sub (M-M') (L-L')
    apply mul_le_mul_of_nonneg_left _ ht
    linarith only [hh]
  have hdxdy : |-(t*L+t*M)/2-(-(t*L'+t*M')/2)|+|t*M-t*L-(t*M'-t*L')|  ≤  
      2*t*(|L-L'|+|M-M'|) := by
    nlinarith only [hdx,hdy,show 0  ≤  t*|L-L'| by positivity,show 0  ≤  t*|M-M'| by positivity]
  have hC : 0 ≤ fullLipConstant B := fullLipConstant_nonneg hB
  have hh := mul_le_mul_of_nonneg_left hdxdy (show 0  ≤  fullLipConstant B*t^3 by positivity)
  linarith only [h,hh]

#print axioms cubicLogCoeff_integrable_integral
#print axioms fullP3_eq_quadratic_add
#print axioms cubicKernel_eq_radial_angular
#print axioms fullR3_lipschitz_logs

end ShellThirdRadialLipschitz

open ShellThirdRadialLipschitz ShellMeanRadialDerivative ShellMeanWindow
namespace VarianceRadialError

/-- Actual normalized mean minus its entire cubic Taylor polynomial. -/
def normalizedMeanThirdResidual (n : ℕ) (u : ℝ) : ℝ :=
  normalizedMeanResidual n u-(1/((n:ℝ)+1))^3*
    meanThirdMomentCoeff (∫ w in u..u+1,relativeLog u w)
      (∫ w in u..u+1,relativeLog u w^2)
      (∫ w in u..u+1,relativeLog u w^3)

def fixedMeanThirdResidual (n : ℕ) (u : ℝ) (p : ℝ×ℝ) : ℝ :=
  fixedMeanResidual n u p-(1/((n:ℝ)+1))^3*
    cubicLogCoeff (shiftedLog u p.1) (shiftedLog u p.2)

theorem normalizedMeanThirdResidual_eq_integral {n : ℕ} {u : ℝ} (hu : 0<u) :
    Integrable (fixedMeanThirdResidual n u) (unitWindow.prod unitWindow) ∧
      normalizedMeanThirdResidual n u=∫ p,fixedMeanThirdResidual n u p ∂unitWindow.prod unitWindow := by
  let t : ℝ := 1/((n:ℝ)+1)
  let L := shiftedLog u
  obtain ⟨hi,he⟩ := normalizedMeanResidual_eq_integral (n := n) hu
  have h1 : Integrable L unitWindow := by simpa [L] using unitWindow_shiftedLog_integrable hu 1
  have h2 : Integrable (fun w=>L w^2) unitWindow := unitWindow_shiftedLog_integrable hu 2
  have h3 : Integrable (fun w=>L w^3) unitWindow := unitWindow_shiftedLog_integrable hu 3
  obtain ⟨hPi,hPval⟩ := cubicLogCoeff_integrable_integral unitWindow L h1 h2 h3
  have hiP := hPi.const_mul (t^3)
  have hEq : fixedMeanThirdResidual n u=fun p=>fixedMeanResidual n u p-t^3*cubicLogCoeff (L p.1) (L p.2) := rfl
  refine ⟨?_,?_⟩
  · rw [hEq]; exact hi.sub hiP
  · have hJ1 : ∫ w,L w ∂unitWindow = ∫ v in u..u+1,relativeLog u v := by
      simpa [L] using unitWindow_shiftedLog_moment u 1
    have hJ2 : ∫ w,L w^2 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^2 :=
      unitWindow_shiftedLog_moment u 2
    have hJ3 : ∫ w,L w^3 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^3 :=
      unitWindow_shiftedLog_moment u 3
    unfold normalizedMeanThirdResidual
    rw [he,hEq,integral_sub hi hiP,integral_const_mul,hPval,hJ1,hJ2,hJ3]

theorem fullMeanThirdResidual_lipschitz_scaled {n : ℕ} (hn : 2 ≤ n)
    {B L M L' M' : ℝ} (hBsmall : (1/((n:ℝ)+1))*B ≤ 1/4)
    (hL : L∈Icc 0 B) (hM : M∈Icc 0 B) (hL' : L'∈Icc 0 B) (hM' : M'∈Icc 0 B) :
    let t : ℝ := 1/((n:ℝ)+1)
    |(fullMeanResidual n (t*L) (t*M)-t^3*cubicLogCoeff L M)-
      (fullMeanResidual n (t*L') (t*M')-t^3*cubicLogCoeff L' M')| ≤ 
      (2*fullLipConstant B+300)*t^4*(|L-L'|+|M-M'|) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t : ℝ := 1/d
  let D := d*(d+2)*(d+4)*(d+6)
  let H := |L-L'|+|M-M'|
  have hB : 0 ≤ B := hL.1.trans hL.2
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t,d]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : 0<D := by dsimp [D]; positivity
  have hDd : d^4 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hd.le 3,sq_nonneg d]
  have htB : t*B ≤ 1 := hBsmall.trans (by norm_num)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hR := fullR3_lipschitz_logs ht ht1 hB htB hL hM hL' hM'
  have ha (z : ℝ) (hz : z∈Icc 0 B) : t*z∈Icc 0 (t*B) :=
    ⟨mul_nonneg ht hz.1,mul_le_mul_of_nonneg_left hz.2 ht⟩
  have hA := angularCorrection_lipschitz_box hn hBsmall (ha L hL) (ha L' hL') (ha M hM) (ha M' hM')
  have hA' : |angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')| ≤ 300*t^4*H := by
    have hA0 : |angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')| ≤ 
        300*(|t*L-t*L'|+|t*M-t*M'|)/D := by
      dsimp [D,d]
      convert hA using 1; ring
    rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_nonneg ht,
      show t*|L-L'|+t*|M-M'|=t*H by dsimp [H]; ring] at hA0
    calc
      _ ≤ 300*(t*H)/D := hA0
      _ ≤ 300*(t*H)/d^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hDd
      _=300*t^5*H := by dsimp [t]; field_simp [hd.ne']
      _ ≤ _ := by
        have hh : t^5 ≤ t^4 := pow_le_pow_of_le_one ht ht1 (by decide)
        have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 300*H by positivity)
        linarith only [h]
  have he (a b : ℝ) : fullMeanResidual n (t*a) (t*b)-t^3*cubicLogCoeff a b=
      fullR3 t (-(t*a+t*b)/2) (t*b-t*a)+angularCorrection n (t*a) (t*b) := by
    unfold fullMeanResidual kernelResidual fullR3
    change cubicKernel t (t*a) (t*b)-quadraticKernel t (t*a) (t*b)+angularCorrection n (t*a) (t*b)-
      t^3*cubicLogCoeff a b=_
    rw [fullP3_eq_quadratic_add,cubicKernel_eq_radial_angular]
    ring
  change |(fullMeanResidual n (t*L) (t*M)-t^3*cubicLogCoeff L M)-
      (fullMeanResidual n (t*L') (t*M')-t^3*cubicLogCoeff L' M')| ≤ _
  rw [he L M,he L' M']
  rw [show fullR3 t (-(t*L+t*M)/2) (t*M-t*L)+angularCorrection n (t*L) (t*M)-
    (fullR3 t (-(t*L'+t*M')/2) (t*M'-t*L')+angularCorrection n (t*L') (t*M'))=
    (fullR3 t (-(t*L+t*M)/2) (t*M-t*L)-fullR3 t (-(t*L'+t*M')/2) (t*M'-t*L'))+
    (angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')) by ring]
  exact (abs_add_le _ _).trans (by dsimp [H] at hA'; linarith only [hR,hA'])

/-- Fourth-order local Lipschitz bound of the actual normalized mean
third-order residual, including actual spherical angular approximation. -/
theorem normalizedMeanThirdResidual_lipschitz {n : ℕ} (hn : 2 ≤ n)
    {ε u v : ℝ} (hε : 0<ε) (hu : ε ≤ u) (hv : ε ≤ v)
    (hsmall : (1/((n:ℝ)+1))*(1/ε) ≤ 1/4) :
    let t : ℝ := 1/((n:ℝ)+1)
    let B := 1/ε
    |normalizedMeanThirdResidual n u-normalizedMeanThirdResidual n v| ≤ 
      ((2*fullLipConstant B+300)*4*B)*t^4*|u-v| := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let B := 1/ε
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hC : 0 ≤ fullLipConstant B := fullLipConstant_nonneg hB.le
  obtain ⟨hiu,heu⟩ := normalizedMeanThirdResidual_eq_integral (n := n) (hε.trans_le hu)
  obtain ⟨hiv,hev⟩ := normalizedMeanThirdResidual_eq_integral (n := n) (hε.trans_le hv)
  rw [heu,hev,←integral_sub hiu hiv]
  have hPt : ∀ᵐ p ∂unitWindow.prod unitWindow,
    ‖fixedMeanThirdResidual n u p-fixedMeanThirdResidual n v p‖ ≤ 
      ((2*fullLipConstant B+300)*4*B)*t^4*|u-v| := by
    filter_upwards [unitWindow_prod_mem] with p hp
    have h1 : p.1∈Icc (0:ℝ) 1 := ⟨hp.1.1.le,hp.1.2⟩
    have h2 : p.2∈Icc (0:ℝ) 1 := ⟨hp.2.1.le,hp.2.2⟩
    have hu1 := shiftedLog_box hε hu h1
    have hu2 := shiftedLog_box hε hu h2
    have hv1 := shiftedLog_box hε hv h1
    have hv2 := shiftedLog_box hε hv h2
    have h := fullMeanThirdResidual_lipschitz_scaled hn hsmall hu1 hu2 hv1 hv2
    have hL1 := shiftedLog_lipschitz hε hu hv h1
    have hL2 := shiftedLog_lipschitz hε hu hv h2
    rw [Real.norm_eq_abs]
    refine h.trans ?_
    have hh : |shiftedLog u p.1-shiftedLog v p.1|+|shiftedLog u p.2-shiftedLog v p.2| ≤ 4*B*|u-v| := by
      dsimp [B]
      have he : 4*(1/ε)=2/ε+2/ε := by ring
      rw [he,add_mul]
      exact add_le_add hL1 hL2
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2*fullLipConstant B+300)*t^4 by positivity)
    linarith only [hh']
  have h := norm_integral_le_of_norm_le_const hPt
  change |∫ p,fixedMeanThirdResidual n u p-fixedMeanThirdResidual n v p ∂unitWindow.prod unitWindow| ≤ _
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h

#print axioms normalizedMeanThirdResidual_eq_integral
#print axioms fullMeanThirdResidual_lipschitz_scaled
#print axioms normalizedMeanThirdResidual_lipschitz
end VarianceRadialError
