/- SPDX-License-Identifier: MIT -/
import ShellGlobalThirdEnvelope
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open ShellMeanTaylor ShellMeanAngular ShellMeanProduct
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open VarianceRadialError ShellMeanRadialDerivative ShellMeanWindow
namespace ShellMeanThird

private theorem shiftedLog_nonneg_all {u v : ℝ} (hu : 0 ≤ u) (hv : v∈Ioc (0:ℝ) 1) :
    0 ≤ shiftedLog u v :=
  relativeLog_nonneg hu ⟨by linarith [hv.1],by linarith [hv.2]⟩

theorem actual_kernel_third_error_shifted_all {n : ℕ} (hn : 2 ≤ n)
    {u v w : ℝ} (hu : 0 ≤ u)
    (hv : v∈Ioc (0:ℝ) 1) (hw : w∈Ioc (0:ℝ) 1) :
    let B := 1+shiftedLog u v+shiftedLog u w
    let t := 1/((n:ℝ)+1)
    let a := t*shiftedLog u v
    let b := t*shiftedLog u w
    |shiftedActualKernel n u (v,w)-uniformPoly3 t (-(a+b)/2) (b-a)| ≤ 
      243*B^6*t^4 := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let B := 1+shiftedLog u v+shiftedLog u w
  let a := t*shiftedLog u v
  let b := t*shiftedLog u w
  have hu0 := hu
  have hv0 : 0<u+v := by linarith [hv.1]
  have hw0 : 0<u+w := by linarith [hw.1]
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t,d]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := shiftedLog_nonneg_all hu hv
  have hM := shiftedLog_nonneg_all hu hw
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have ha : 0 ≤ a := mul_nonneg ht hL
  have hb : 0 ≤ b := mul_nonneg ht hM
  have haB : a ≤ B*t := by dsimp [a,B]; nlinarith only [mul_nonneg ht hM,ht]
  have hbB : b ≤ B*t := by dsimp [b,B]; nlinarith only [mul_nonneg ht hL,ht]
  have h3 := actual_kernel_third_error_global ht ht1 hB ha hb haB hbB
  dsimp only at h3
  have hEq := shell_actual_kernel_normalized_residual (n := n) hu0 hv0 hw0
  change shiftedActualKernel n u (v,w)=quadraticKernel t a b+fullMeanResidual n a b at hEq
  unfold fullMeanResidual kernelResidual at hEq
  rw [show quadraticKernel t a b+(cubicKernel t a b-quadraticKernel t a b+angularCorrection n a b)=
    cubicKernel t a b+angularCorrection n a b by ring] at hEq
  have hAng : |angularCorrection n a b| ≤ 27*t^4 := by
    let D : ℝ := d*(d+2)*(d+4)*(d+6)
    have hD : 0<D := by dsimp [D]; positivity
    have hDd : d^4 ≤ D := by dsimp [D]; nlinarith [pow_nonneg hd.le 3,sq_nonneg d]
    have h := angularError_bound hn (b-a)
    have h' : |angularError n (b-a)| ≤ 105/(4*D) := by
      dsimp [D,d]
      convert h using 1; ring
    have hF : 0 ≤ zeroAngle a b := Real.sqrt_nonneg _
    have hF1 : zeroAngle a b ≤ 1 := by
      unfold zeroAngle
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [Real.exp_le_one_iff.mpr (show -(2*a) ≤ 0 by linarith),
          Real.exp_le_one_iff.mpr (show -(2*b) ≤ 0 by linarith)]
    unfold angularCorrection
    rw [abs_mul,abs_of_nonneg hF]
    calc
      _  ≤  1*(105/(4*D)) := mul_le_mul hF1 h' (abs_nonneg _) (by norm_num)
      _  ≤  105/(4*d^4) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _  ≤  27*t^4 := by dsimp [t]; field_simp [hd.ne']; norm_num
  change |shiftedActualKernel n u (v,w)-uniformPoly3 t (-(a+b)/2) (b-a)| ≤ _
  rw [hEq,show cubicKernel t a b+angularCorrection n a b-uniformPoly3 t (-(a+b)/2) (b-a)=
    (cubicKernel t a b-uniformPoly3 t (-(a+b)/2) (b-a))+angularCorrection n a b by ring]
  refine (abs_add_le _ _).trans ?_
  change |cubicKernel t a b-uniformPoly3 t (-(a+b)/2) (b-a)| + |angularCorrection n a b| ≤ _
  change |cubicKernel t a b-uniformPoly3 t (-(a+b)/2) (b-a)| ≤ _ at h3
  have hB6 : (1:ℝ) ≤ B^6 := by simpa using pow_le_pow_right₀ hB (show 0 ≤ 6 by decide)
  have hh := mul_le_mul_of_nonneg_right hB6 (pow_nonneg ht 4)
  nlinarith only [h3,hAng,hh]

/-- Ball endpoint integrability follows from the explicitly nonzero factorial
moment, without imposing a positive inner radius. -/
theorem unitWindow_shiftedLog_integrable_all {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    Integrable (fun w=>shiftedLog u w^k) VarianceRadialError.unitWindow := by
  rcases hu.eq_or_lt with h|h
  · subst u
    apply Integrable.of_integral_ne_zero
    rw [unitWindow_shiftedLog_moment,zero_add,relativeLog_ball_moment]
    positivity
  · exact unitWindow_shiftedLog_integrable h k

private theorem window_third_polynomial_all {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    let j := fun k : ℕ => ∫ v in u..u+1, relativeLog u v^k
    let T := fun p : ℝ×ℝ => uniformPoly3 t (-(t*shiftedLog u p.1+t*shiftedLog u p.2)/2)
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
      (unitWindow_shiftedLog_integrable_all hu a).smul_prod (unitWindow_shiftedLog_integrable_all hu b)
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
  have hTeq : (fun p : ℝ×ℝ => uniformPoly3 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1))=T := by
    funext p
    dsimp [T,c0,c1,c2,c11,c3,c21,m,uniformPoly3]
    simp only [pow_zero,pow_one,mul_one,one_mul]
    ring
  change Integrable (fun p : ℝ×ℝ => uniformPoly3 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1)) (μ.prod μ) ∧ _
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


private theorem three_log_sixth_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x+y)^6 ≤ 729*(1+x^6+y^6) := by
  let m := max (1:ℝ) (max x y)
  have h1 : 1 ≤ m := le_max_left _ _
  have h2 : x ≤ m := (le_max_left x y).trans (le_max_right _ _)
  have h3 : y ≤ m := (le_max_right x y).trans (le_max_right _ _)
  have hsum : 1+x+y ≤ 3*m := by linarith
  have hsum0 : 0 ≤ 1+x+y := by positivity
  have hp := pow_le_pow_left₀ hsum0 hsum 6
  have hm : m^6 ≤ 1+x^6+y^6 := by
    dsimp [m]
    rcases le_total x y with hxy|hyx
    · rw [max_eq_right hxy]
      rcases le_total (1:ℝ) y with h|h
      · rw [max_eq_right h]
        nlinarith only [pow_nonneg hx 6,pow_nonneg hy 6]
      · rw [max_eq_left h]
        nlinarith only [pow_nonneg hx 6,pow_nonneg hy 6]
    · rw [max_eq_left hyx]
      rcases le_total (1:ℝ) x with h|h
      · rw [max_eq_right h]
        nlinarith only [pow_nonneg hx 6,pow_nonneg hy 6]
      · rw [max_eq_left h]
        nlinarith only [pow_nonneg hx 6,pow_nonneg hy 6]
  nlinarith only [hp,hm]

/-- The normalized actual mean-distance third Taylor estimate is uniform
for every nonnegative inner-volume parameter, including the ball. -/
theorem shell_normalized_actual_mean_third_taylor_all (n : ℕ) (hn : 2 ≤ n)
    (u : ℝ) (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ => ∫ v in u..u+1, relativeLog u v^k
    let μ := volumeShellMeasure (Space n) u (u+1)
    |innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1))-
      (1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024))| ≤ 
        (243*729*1441)*t^4 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let L := shiftedLog u
  let μ := VarianceRadialError.unitWindow
  let T (p : ℝ×ℝ) := uniformPoly3 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1)
  let E (p : ℝ×ℝ) := 243*729*t^4*(1+L p.1^6+L p.2^6)
  obtain ⟨hT,hTv⟩ := window_third_polynomial_all hu t
  have hTk : Integrable T (μ.prod μ) := hT
  have hF := shiftedActualKernel_integrable n u
  have hL := unitWindow_shiftedLog_integrable_all hu 6
  have hI1 : Integrable (fun p : ℝ×ℝ=>L p.1^6) (μ.prod μ) := by
    simpa only [smul_eq_mul,mul_one] using hL.smul_prod (integrable_const (1:ℝ) (μ:=μ))
  have hI2 : Integrable (fun p : ℝ×ℝ=>L p.2^6) (μ.prod μ) := by
    simpa only [smul_eq_mul,one_mul] using (integrable_const (1:ℝ) (μ:=μ)).smul_prod hL
  have hC : Integrable (fun _ : ℝ×ℝ=>(1:ℝ)) (μ.prod μ) := integrable_const _
  have hE : Integrable E (μ.prod μ) := ((hC.add hI1).add hI2).const_mul _
  have hPt : ∀ᵐ p ∂μ.prod μ, ‖shiftedActualKernel n u p-T p‖  ≤  E p := by
    filter_upwards [unitWindow_prod_mem] with p hp
    rw [Real.norm_eq_abs]
    have h := actual_kernel_third_error_shifted_all hn hu hp.1 hp.2
    dsimp only at h
    have h6 := three_log_sixth_bound (shiftedLog_nonneg_all hu hp.1) (shiftedLog_nonneg_all hu hp.2)
    have hh := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 243*t^4 by positivity)
    exact h.trans (by dsimp [E,L]; nlinarith only [hh])
  have h := norm_integral_le_of_norm_le hE hPt
  rw [integral_sub hF hTk,Real.norm_eq_abs] at h
  have hJ := unitWindow_shiftedLog_moment u 6
  have hI1val : (∫ p : ℝ×ℝ,L p.1^6 ∂μ.prod μ)=∫ v,L v^6 ∂μ := by
    simpa only [mul_one,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_prod_mul (μ:=μ) (ν:=μ) (fun v=>L v^6) (fun _=>(1:ℝ)))
  have hI2val : (∫ p : ℝ×ℝ,L p.2^6 ∂μ.prod μ)=∫ v,L v^6 ∂μ := by
    simpa only [one_mul,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_prod_mul (μ:=μ) (ν:=μ) (fun _=>(1:ℝ)) (fun v=>L v^6))
  have hEVal : (∫ p,E p ∂μ.prod μ) ≤ 243*729*1441*t^4 := by
    unfold E
    erw [integral_const_mul,integral_add (hC.add hI1) hI2,integral_add hC hI1,
      integral_const,hI1val,hI2val]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change 243*729*t^4*(1+(∫ v, shiftedLog u v^6 ∂VarianceRadialError.unitWindow)+
      (∫ v, shiftedLog u v^6 ∂VarianceRadialError.unitWindow)) ≤ _
    rw [hJ]
    have hj := (relativeLog_moment_bounds hu 6).2
    norm_num [Nat.factorial] at hj
    nlinarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ 486*729*t^4 by positivity)]
  have h' := h.trans hEVal
  change |(∫ p,shiftedActualKernel n u p ∂μ.prod μ)-
    (∫ p,T p ∂μ.prod μ)| ≤ _ at h'
  have he := normalizedActualMean_eq_unitWindow (n:=n) hu
  rw [←he] at h'
  change (∫ p,T p ∂μ.prod μ)=_ at hTv
  rw [hTv] at h'
  exact h'

#print axioms actual_kernel_third_error_shifted_all
#print axioms unitWindow_shiftedLog_integrable_all
#print axioms shell_normalized_actual_mean_third_taylor_all
end ShellMeanThird
