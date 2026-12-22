/- SPDX-License-Identifier: MIT -/
import ShellGlobalThirdIntegral
import ShellActualThirdVarianceTaylor
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanWindow ShellMeanRadialDerivative ShellMeanThird ShellVarianceThird
namespace VarianceRadialError

private theorem exp_neg_cubic_global {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x)-(1-x+x^2/2-x^3/6)| ≤ 4*x^4 := by
  by_cases h : x ≤ 1
  · have hTaylor := exp_cubic_error (x:= -x) (by rw [abs_neg,abs_of_nonneg hx]; exact h)
    rw [show 1+-x+(-x)^2/2+(-x)^3/6=1-x+x^2/2-x^3/6 by ring] at hTaylor
    rw [show (-x)^4=x^4 by ring] at hTaylor
    exact hTaylor.trans (by nlinarith only [pow_nonneg hx 4])
  · have h1 : 1 ≤ x := (lt_of_not_ge h).le
    have h13 : x ≤ x^3 := by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
    have h23 : x^2 ≤ x^3 := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
    have h03 : (1:ℝ) ≤ x^3 := by simpa using pow_le_pow_right₀ h1 (show 0 ≤ 3 by decide)
    have h34 : x^3 ≤ x^4 := pow_le_pow_right₀ h1 (show 3 ≤ 4 by decide)
    have hP : |1-x+x^2/2-x^3/6| ≤ 3*x^3 := by
      apply abs_le.mpr
      constructor <;> linarith only [h13,h23,h03,pow_nonneg hx 3,sq_nonneg x,hx]
    have hE : |Real.exp (-x)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    calc
      _  ≤  |Real.exp (-x)|+|1-x+x^2/2-x^3/6| := by
        rw [sub_eq_add_neg (Real.exp (-x))]
        exact (abs_add_le (Real.exp (-x)) (-(1-x+x^2/2-x^3/6))).trans_eq (by rw [abs_neg])
      _  ≤  1+3*x^3 := add_le_add hE hP
      _  ≤  4*x^4 := by linarith

theorem shell_normalized_actual_second_third_taylor_all {n : ℕ} {u : ℝ}
    (hu : 0 ≤ u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let J1 := ∫ v in u..u+1,relativeLog u v
    let J2 := ∫ v in u..u+1,relativeLog u v^2
    let J3 := ∫ v in u..u+1,relativeLog u v^3
    let μ := volumeShellMeasure (Space n) u (u+1)
    |(∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) -
      (1-2*t*J1+2*t^2*J2-(4/3)*t^3*J3)| ≤ 1536*t^4 := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let L := shiftedLog u
  have ht : 0<t := by dsimp [t]; positivity
  have hi1 : Integrable L unitWindow := by simpa [L] using unitWindow_shiftedLog_integrable_all hu 1
  have hi2 : Integrable (fun w => L w^2) unitWindow := unitWindow_shiftedLog_integrable_all hu 2
  have hi3 : Integrable (fun w => L w^3) unitWindow := unitWindow_shiftedLog_integrable_all hu 3
  let P (w : ℝ) := 1-2*t*L w+2*t^2*L w^2-(4/3)*t^3*L w^3
  let E (w : ℝ) := Real.exp (-(2*(t*L w)))
  have hiP : Integrable P unitWindow :=
    (((integrable_const _).sub (hi1.const_mul _)).add (hi2.const_mul _)).sub (hi3.const_mul _)
  have hPval : (∫ w, P w ∂unitWindow) =
      1-2*t*(∫ v in u..u+1,relativeLog u v)+
        2*t^2*(∫ v in u..u+1,relativeLog u v^2)-
        (4/3)*t^3*(∫ v in u..u+1,relativeLog u v^3) := by
    unfold P
    erw [integral_sub (((integrable_const _).sub (hi1.const_mul _)).add (hi2.const_mul _)) (hi3.const_mul _),
      integral_add ((integrable_const _).sub (hi1.const_mul _)) (hi2.const_mul _),
      integral_sub (integrable_const _) (hi1.const_mul _),
      integral_const,integral_const_mul,integral_const_mul,integral_const_mul]
    have hM1 : ∫ w,L w ∂unitWindow = ∫ v in u..u+1,relativeLog u v := by
      simpa [L] using unitWindow_shiftedLog_moment u 1
    have hM2 : ∫ w,L w^2 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^2 :=
      unitWindow_shiftedLog_moment u 2
    have hM3 : ∫ w,L w^3 ∂unitWindow = ∫ v in u..u+1,relativeLog u v^3 :=
      unitWindow_shiftedLog_moment u 3
    rw [hM1,hM2,hM3]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  have hEmeas : Measurable E := by unfold E L shiftedLog relativeLog; fun_prop
  have hiE : Integrable E unitWindow := by
    apply (integrable_const (1:ℝ)).mono' hEmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have hL : 0 ≤ L w := relativeLog_nonneg hu ⟨by linarith [hw.1],by linarith [hw.2]⟩
    unfold E
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hL0 : 0 ≤ L w := hL
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [normalizedSecondMoment_eq_unitWindow hu,← hPval]
  change |(∫ w,E w ∂unitWindow)-(∫ w,P w ∂unitWindow)| ≤ 1536*t^4
  rw [← integral_sub hiE hiP]
  let G (w : ℝ) := 64*t^4*(L w)^4
  have hI4 := unitWindow_shiftedLog_integrable_all hu 4
  have hG : Integrable G unitWindow := hI4.const_mul _
  have hPt : ∀ᵐ w ∂unitWindow, ‖E w-P w‖ ≤ G w := by
    filter_upwards [ae_restrict_mem (μ := volume) (s:=Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have hL0 : 0 ≤ L w := relativeLog_nonneg hu ⟨by linarith [hw.1],by linarith [hw.2]⟩
    have h := exp_neg_cubic_global (x:=2*(t*L w)) (by positivity)
    have heq : 1-2*(t*L w)+(2*(t*L w))^2/2-(2*(t*L w))^3/6=P w := by unfold P; ring
    rw [heq] at h
    rw [Real.norm_eq_abs]
    exact h.trans_eq (by dsimp [G]; ring)
  have h := norm_integral_le_of_norm_le hG hPt
  have hGval : (∫ w,G w ∂unitWindow) ≤ 1536*t^4 := by
    unfold G
    rw [integral_const_mul]
    change 64*t^4*(∫ w,shiftedLog u w^4 ∂unitWindow) ≤ _
    rw [unitWindow_shiftedLog_moment]
    have hj := (relativeLog_moment_bounds hu 4).2
    norm_num [Nat.factorial] at hj
    nlinarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ 64*t^4 by positivity)]
  simpa only [Real.norm_eq_abs] using h.trans hGval

/-- The unscaled third-order variance expansion is uniform on each compact
nonnegative volume interval, including the solid ball. -/
theorem shell_unnormalized_actual_variance_third_taylor_all_compact
    {U : ℝ} (hU : 0 ≤ U) :
    ∃ K>0,∃ N : ℕ,∀ n ≥ N,∀ u∈Icc 0 U,
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ=>∫ v in u..u+1,relativeLog u v^k
    |actualShellVariance n u-
      (t/2+t^2*actualHighDimCoefficient u+t^3*unscaledThirdCoeff (j 1) (j 2) (j 3) (Real.log (u+1)))| ≤ K*t^4 := by
  let Km : ℝ := 243*729*1441
  let K1 := Km+1536
  let K := 24*(K1+100)^2+48*U^4+2*U^3+U+100
  have hK1 : 0 ≤ K1 := by dsimp [K1,Km]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*U+3)
  refine ⟨10*K^3,by positivity,N,?_⟩
  intro n hn u hu
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let j := fun k : ℕ=>∫ v in u..u+1,relativeLog u v^k
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let M := innerSpaceMean μ μ/(Real.sqrt 2*R)
  let S := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2)
  have hd : 0<d := by dsimp [d]; positivity
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 2 ≤ n := by
    have hh : (2:ℝ) ≤ n := by linarith only [hNn,hN,hU]
    exact_mod_cast hh
  have hsmall : 2*t*U ≤ 1 := by
    dsimp [t]
    rw [show 2*(1/d)*U=(2*U)/d by ring,div_le_one hd]
    dsimp [d]
    linarith only [hNn,hN]
  have hLU : Real.log (u+1) ≤ U := by
    have hh := Real.log_le_sub_one_of_pos (show 0<u+1 by linarith [hu.1])
    linarith only [hh,hu.2]
  have hMu := shell_normalized_actual_mean_third_taylor_all n hn2 u hu.1
  change |M-(1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
    t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024))| ≤ Km*t^4 at hMu
  have hMean : |M-(1+meanFirst (j 1)*t+meanSecond (j 1) (j 2)*t^2+
    meanThird (j 1) (j 2) (j 3)*t^3)| ≤ K1*t^4 := by
    rw [show 1+meanFirst (j 1)*t+meanSecond (j 1) (j 2)*t^2+
       meanThird (j 1) (j 2) (j 3)*t^3=
       1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
        t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024) by
          unfold meanFirst meanSecond meanThird; ring]
    exact hMu.trans (mul_le_mul_of_nonneg_right (by dsimp [K1]; linarith) (by positivity))
  have hSu := shell_normalized_actual_second_third_taylor_all (n:=n) hu.1
  have hSu' : |S-(1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3)| ≤ 1536*t^4 := by
    simpa only [j,pow_one,t,d,S,R,μ] using hSu
  have hS := hSu'.trans (mul_le_mul_of_nonneg_right (show 1536 ≤ K1 by dsimp [K1,Km]; norm_num) (pow_nonneg (show 0 ≤ t by positivity) 4))
  exact shell_third_variance_of_actual_moments hu.1 hLU hsmall hK1 hMean hS

/-- Actual unit-volume ball (radial volume parameter zero) has cubic
coefficient -313/64, with an absolute fourth-order error. -/
theorem shell_ball_variance_third_taylor :
    ∃ K>0,∃ N : ℕ,∀ n ≥ N,
      let t : ℝ := 1/((n:ℝ)+1)
      |actualShellVariance n 0-(t/2+7*t^2/16-313*t^3/64)| ≤ K*t^4 := by
  obtain ⟨K,hK,N,h⟩ := shell_unnormalized_actual_variance_third_taylor_all_compact (U:=0) (le_refl 0)
  refine ⟨K,hK,N,?_⟩
  intro n hn
  have hh := h n hn 0 ⟨le_refl 0,le_refl 0⟩
  dsimp only at hh ⊢
  have h1 : (∫ v in (0:ℝ)..0+1,relativeLog 0 v^1)=1 := by rw [zero_add,relativeLog_ball_moment]; norm_num
  have h2 : (∫ v in (0:ℝ)..0+1,relativeLog 0 v^2)=2 := by rw [zero_add,relativeLog_ball_moment]; norm_num
  have h3 : (∫ v in (0:ℝ)..0+1,relativeLog 0 v^3)=6 := by rw [zero_add,relativeLog_ball_moment]; norm_num
  have hc : actualHighDimCoefficient 0=7/16 := by
    unfold actualHighDimCoefficient
    dsimp only
    have h1' : (∫ v in (0:ℝ)..0+1,relativeLog 0 v)=1 := by simpa only [pow_one] using h1
    rw [h1',h2]
    norm_num
  have hb : unscaledThirdCoeff 1 2 6 (Real.log (0+1))=-(313/64) := by
    unfold unscaledThirdCoeff varianceSecondCoeff varianceThirdCoeff
    norm_num
  rw [hc,h1,h2,h3,hb] at hh
  let t : ℝ := 1/((n:ℝ)+1)
  change |actualShellVariance n 0-(t/2+t^2*(7/16)+t^3*(-(313/64)))| ≤ K*t^4 at hh
  rw [show t/2+t^2*(7/16)+t^3*(-(313/64))=t/2+7*t^2/16-313*t^3/64 by ring] at hh
  exact hh

#print axioms shell_normalized_actual_second_third_taylor_all
#print axioms shell_unnormalized_actual_variance_third_taylor_all_compact
#print axioms shell_ball_variance_third_taylor
end VarianceRadialError
