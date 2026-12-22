/- SPDX-License-Identifier: MIT -/
import ShellSecondThirdTaylor
import ShellThirdVarianceAlgebra
import ShellVarianceScaleTaylor

set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellVarianceThird ShellMeanThird
namespace VarianceRadialError

private theorem coefficient_bound {j k m : ℝ}
    (hj : 0 ≤ j ∧ j ≤ 1) (hk : 0 ≤ k ∧ k ≤ 2) (hm : 0 ≤ m ∧ m ≤ 6) :
    |meanFirst j| ≤ 10 ∧ |meanSecond j k| ≤ 10 ∧ |meanThird j k m| ≤ 10 ∧
    |varianceSecondCoeff j k| ≤ 10 ∧ |varianceThirdCoeff j k m| ≤ 30 := by
  have hj2 : j^2 ≤ 1 := by simpa using pow_le_pow_left₀ hj.1 hj.2 2
  have hj3 : j^3 ≤ 1 := by simpa using pow_le_pow_left₀ hj.1 hj.2 3
  have hjk : j*k ≤ 2 := by nlinarith only [mul_le_mul hj.2 hk.2 hk.1 (by norm_num : (0:ℝ) ≤ 1)]
  have hjk0 : 0 ≤ j*k := mul_nonneg hj.1 hk.1
  unfold meanFirst meanSecond meanThird varianceSecondCoeff varianceThirdCoeff
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith only [hj.1,hj.2,hk.1,hk.2,hm.1,hm.2,sq_nonneg j,pow_nonneg hj.1 3,hj2,hj3,hjk,hjk0]

private theorem normalizedMean_abs_bound {t a b c M E : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hE : 0 ≤ E)
    (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : |c| ≤ 10)
    (hM : |M-(1+a*t+b*t^2+c*t^3)| ≤ E*t^4) : |M| ≤ 31+E := by
  have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 2
  have ht3 : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 3
  have ht4 : t^4 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 4
  have h1 : |a*t| ≤ 10 := by
    rw [abs_mul,abs_of_nonneg ht]
    nlinarith only [mul_le_mul ha ht1 ht (by norm_num : (0:ℝ) ≤ 10)]
  have h2 : |b*t^2| ≤ 10 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    nlinarith only [mul_le_mul hb ht2 (sq_nonneg t) (by norm_num : (0:ℝ) ≤ 10)]
  have h3 : |c*t^3| ≤ 10 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht 3)]
    nlinarith only [mul_le_mul hc ht3 (pow_nonneg ht 3) (by norm_num : (0:ℝ) ≤ 10)]
  have h4 : |M-(1+a*t+b*t^2+c*t^3)| ≤ E :=
    hM.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht4 hE)
  calc
    _  ≤  |M-(1+a*t+b*t^2+c*t^3)|+|1+a*t+b*t^2+c*t^3| := by
      have hh := abs_add_le (M-(1+a*t+b*t^2+c*t^3)) (1+a*t+b*t^2+c*t^3)
      rw [sub_add_cancel] at hh
      exact hh
    _  ≤  _ := by
      have hh1 := abs_add_le (1:ℝ) (a*t)
      have hh2 := abs_add_le (1+a*t) (b*t^2)
      have hh3 := abs_add_le (1+a*t+b*t^2) (c*t^3)
      rw [abs_one] at hh1
      linarith only [h4,h1,h2,h3,hh1,hh2,hh3]

private theorem radius_squared_third_bound {t L U : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hL : 0 ≤ L) (hLU : L ≤ U)
    (hsmall : 2*t*U ≤ 1) :
    |Real.exp (2*t*L)| ≤ 3 ∧
    |Real.exp (2*t*L)-(1+2*L*t+2*L^2*t^2)| ≤ (48*U^4+2*U^3)*t^3 := by
  let x := 2*t*L
  have hU : 0 ≤ U := hL.trans hLU
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxU : x ≤ 2*t*U := mul_le_mul_of_nonneg_left hLU (by positivity)
  have hx1 : x ≤ 1 := hxU.trans hsmall
  have hxabs : |x| ≤ 1 := by rwa [abs_of_nonneg hx]
  have hExp := exp_cubic_error hxabs
  have hx2 : x^2 ≤ x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hxabs)).2
  have hE : Real.exp x ≤ 3 := by linarith only [he,hx2,hx1]
  refine ⟨by rw [abs_of_pos (Real.exp_pos _)]; exact hE,?_⟩
  have h3 := pow_le_pow_left₀ hx hxU 3
  have h4 := pow_le_pow_left₀ hx hxU 4
  have ht4 : t^4 ≤ t^3 := pow_le_pow_of_le_one ht ht1 (show 3 ≤ 4 by decide)
  have hh := abs_add_le (Real.exp x-(1+x+x^2/2+x^3/6)) (x^3/6)
  rw [abs_of_nonneg (by positivity : 0 ≤ x^3/6)] at hh
  have hE3 : |Real.exp x-(1+x+x^2/2)| ≤ 3*x^4+x^3/6 := by
    rw [show Real.exp x-(1+x+x^2/2)=Real.exp x-(1+x+x^2/2+x^3/6)+x^3/6 by ring]
    linarith only [hh,hExp]
  change |Real.exp x-(1+2*L*t+2*L^2*t^2)| ≤ _
  rw [show 1+2*L*t+2*L^2*t^2=1+x+x^2/2 by dsimp [x]; ring]
  have hh' := mul_le_mul_of_nonneg_left ht4 (pow_nonneg hU 4)
  nlinarith only [hE3,h3,h4,hh',show 0 ≤ U^3*t^3 by positivity]

/-- Combines validated actual first and second moment third-order expansions
and removes the squared-radius normalization. No assumption about optimizing shells. -/
theorem shell_third_variance_of_actual_moments {n : ℕ} {u U K1 : ℝ}
    (hu : 0 ≤ u) (hLU : Real.log (u+1) ≤ U) (hsmall : 2*(1/((n:ℝ)+1))*U ≤ 1)
    (hK1 : 0 ≤ K1)
    (hmean :
      let t : ℝ := 1/((n:ℝ)+1)
      let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
      let μ := volumeShellMeasure (Space n) u (u+1)
      |innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1))-
        (1+meanFirst (j 1)*t+meanSecond (j 1) (j 2)*t^2+
          meanThird (j 1) (j 2) (j 3)*t^3)| ≤ K1*t^4)
    (hsecond :
      let t : ℝ := 1/((n:ℝ)+1)
      let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
      let μ := volumeShellMeasure (Space n) u (u+1)
      |(∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2)-
        (1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3)| ≤ K1*t^4) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
    let K := 24*(K1+100)^2+48*U^4+2*U^3+U+100
    |actualShellVariance n u-
      (t/2+t^2*actualHighDimCoefficient u+t^3*unscaledThirdCoeff (j 1) (j 2) (j 3) (Real.log (u+1)))| ≤ 
      10*K^3*t^4 := by
  dsimp only at hmean hsecond ⊢
  let d : ℝ := (n:ℝ)+1
  let t : ℝ := 1/d
  let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let L := Real.log (u+1)
  let M := innerSpaceMean μ μ/(Real.sqrt 2*R)
  let S := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2)
  let a := meanFirst (j 1)
  let b := meanSecond (j 1) (j 2)
  let c := meanThird (j 1) (j 2) (j 3)
  let V := actualShellVariance n u/R^2
  let C2 := varianceSecondCoeff (j 1) (j 2)
  let C3 := varianceThirdCoeff (j 1) (j 2) (j 3)
  let K0 := K1+100
  let K := 24*K0^2+48*U^4+2*U^3+U+100
  have hd : 0<d := by dsimp [d]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t,d]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR : 0<R := Real.rpow_pos_of_pos (by linarith) _
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hU : 0 ≤ U := hL.trans hLU
  have hj1 : 0 ≤ j 1 ∧ j 1 ≤ 1 := by simpa only [j,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hu 1
  have hj2 : 0 ≤ j 2 ∧ j 2 ≤ 2 := by simpa [j,Nat.factorial_succ] using relativeLog_moment_bounds hu 2
  have hj3 : 0 ≤ j 3 ∧ j 3 ≤ 6 := by simpa [j,Nat.factorial_succ] using relativeLog_moment_bounds hu 3
  obtain ⟨ha,hb,hc,hC2,hC3⟩ := coefficient_bound hj1 hj2 hj3
  change |M-(1+a*t+b*t^2+c*t^3)| ≤ K1*t^4 at hmean
  change |S-(1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3)| ≤ K1*t^4 at hsecond
  have hM := normalizedMean_abs_bound ht ht1 hK1 ha hb hc hmean
  have hK0 : 1 ≤ K0 := by dsimp [K0]; linarith
  have hB : K1*t^4 ≤ K0*t^4 := mul_le_mul_of_nonneg_right (by dsimp [K0]; linarith) (pow_nonneg ht 4)
  have hS' : |S-(1+(-2*j 1)*t+(2*j 2)*t^2+(-4*j 3/3)*t^3)| ≤ K0*t^4 := by
    rw [show 1+(-2*j 1)*t+(2*j 2)*t^2+(-4*j 3/3)*t^3=
      1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3 by ring]
    exact hsecond.trans hB
  have hv := normalized_variance_third_remainder ht ht1 hK0
    (ha.trans (by dsimp [K0]; linarith))
    (hb.trans (by dsimp [K0]; linarith))
    (hc.trans (by dsimp [K0]; linarith))
    (hM.trans (by dsimp [K0]; linarith))
    (hmean.trans hB) hS'
  have hVeq : V=2*S-2*M^2 := by
    unfold V actualShellVariance pairDistanceVariance S M
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    field_simp [hR.ne']
    rfl
  obtain ⟨hc1,hc2,hc3⟩ := variance_coefficient_identity (j 1) (j 2) (j 3)
  change 2*(-2*j 1-2*a)=1/2 at hc1
  change 2*(2*j 2-2*b-a^2)=C2 at hc2
  change 2*(-4*j 3/3-2*c-2*a*b)=C3 at hc3
  rw [←hVeq,hc1,hc2,hc3] at hv
  have hRad : R^2=Real.exp (2*t*L) := by
    change ((u+1)^d⁻¹)^2=_
    rw [←Real.rpow_mul_natCast (show 0 ≤ u+1 by linarith),Real.rpow_def_of_pos (show 0<u+1 by linarith)]
    congr 1
    dsimp [t,L]
    ring
  obtain ⟨hExp,hExp3⟩ := radius_squared_third_bound ht ht1 hL hLU hsmall
  rw [←hRad] at hExp hExp3
  have hKB : 24*K0^2 ≤ K := by dsimp [K]; linarith [show 0 ≤ 48*U^4 by positivity,show 0 ≤ 2*U^3 by positivity]
  have hKexp : 48*U^4+2*U^3 ≤ K := by dsimp [K]; linarith [show 0 ≤ 24*K0^2 by positivity]
  have hKU : U ≤ K := by dsimp [K]; linarith [show 0 ≤ 24*K0^2 by positivity,show 0 ≤ 48*U^4 by positivity,show 0 ≤ 2*U^3 by positivity]
  have hK100 : 100 ≤ K := by dsimp [K]; linarith [show 0 ≤ 24*K0^2 by positivity,show 0 ≤ 48*U^4 by positivity,show 0 ≤ 2*U^3 by positivity]
  have hV : |V-(t/2+C2*t^2+C3*t^3)| ≤ K*t^4 := by
    have h := hv.trans (mul_le_mul_of_nonneg_right hKB (pow_nonneg ht 4))
    rw [show (1/2:ℝ)*t+C2*t^2+C3*t^3=t/2+C2*t^2+C3*t^3 by ring] at h
    exact h
  have h := unscaled_variance_third_remainder ht ht1 (show 1 ≤ K by linarith)
    (show |L| ≤ K by rw [abs_of_nonneg hL]; exact hLU.trans hKU)
    (hC2.trans (by linarith)) (hC3.trans (by linarith)) (hExp.trans (by linarith))
    (hExp3.trans (mul_le_mul_of_nonneg_right hKexp (pow_nonneg ht 3))) hV
  have he : R^2*V=actualShellVariance n u := by dsimp [V]; field_simp [hR.ne']
  rw [he] at h
  have hcoef : C2+L=actualHighDimCoefficient u := by
    unfold C2 varianceSecondCoeff actualHighDimCoefficient j L
    simp only [pow_one]
    ring
  have hcoef3 : C3+2*L*C2+L^2=unscaledThirdCoeff (j 1) (j 2) (j 3) L := rfl
  rw [hcoef,hcoef3] at h
  change |actualShellVariance n u-
    (t/2+t^2*actualHighDimCoefficient u+t^3*unscaledThirdCoeff (j 1) (j 2) (j 3) L)| ≤ 10*K^3*t^4
  rw [show t/2+actualHighDimCoefficient u*t^2+unscaledThirdCoeff (j 1) (j 2) (j 3) L*t^3=
    t/2+t^2*actualHighDimCoefficient u+t^3*unscaledThirdCoeff (j 1) (j 2) (j 3) L by ring] at h
  exact h

#print axioms coefficient_bound
#print axioms normalizedMean_abs_bound
#print axioms radius_squared_third_bound
#print axioms shell_third_variance_of_actual_moments

/-- Actual fourth-order remainder after the third-order variance expansion
on any fixed positive compact interval of shell volume parameters. -/
theorem shell_unnormalized_actual_variance_third_taylor_compact
    {ε U : ℝ} (hε : 0<ε) (hU : ε ≤ U) :
    ∃ K>0, ∃ N : ℕ, ∀ n ≥ N, ∀ u∈Icc ε U,
    let t : ℝ := 1/((n:ℝ)+1)
    let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
    |actualShellVariance n u-
      (t/2+t^2*actualHighDimCoefficient u+t^3*unscaledThirdCoeff (j 1) (j 2) (j 3) (Real.log (u+1)))| ≤ 
      K*t^4 := by
  obtain ⟨Km,hKm,Nm,hM⟩ := shell_normalized_actual_mean_third_taylor hε
  let B := 1/ε
  let K1 := Km+48*B^4
  let K := 24*(K1+100)^2+48*U^4+2*U^3+U+100
  have hB : 0<B := by dsimp [B]; positivity
  have hU0 : 0<U := hε.trans_le hU
  have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((Nm:ℝ)+2*B+2*U+3)
  refine ⟨10*K^3,by positivity,N,?_⟩
  intro n hn u hu
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let j := fun k : ℕ => ∫ v in u..u+1,relativeLog u v^k
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let M := innerSpaceMean μ μ/(Real.sqrt 2*R)
  let S := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2)
  have hd : 0<d := by dsimp [d]; positivity
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hNm : Nm ≤ n := by
    have hh : (Nm:ℝ) ≤ n := by linarith only [hNn,hN,hB,hU0]
    exact_mod_cast hh
  have hds : 2/ε ≤ d := by
    have hh : 2*B ≤ d := by
      dsimp [d]
      linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α := ℝ) Nm]
    dsimp [B] at hh
    linarith only [hh,show 2*(1/ε)=2/ε by ring]
  have hsmall : 2*t*U ≤ 1 := by
    dsimp [t]
    rw [show 2*(1/d)*U=(2*U)/d by ring,div_le_one hd]
    dsimp [d]
    linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α := ℝ) Nm]
  have hu0 : 0 ≤ u := (hε.trans_le hu.1).le
  have hLU : Real.log (u+1) ≤ U := by
    have hh := Real.log_le_sub_one_of_pos (show 0<u+1 by linarith)
    linarith only [hh,hu.2]
  have hMu := hM n hNm u hu.1
  change |M-(1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
        t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024))| ≤ Km*t^4 at hMu
  have hMean :
      |M-(1+meanFirst (j 1)*t+meanSecond (j 1) (j 2)*t^2+
        meanThird (j 1) (j 2) (j 3)*t^3)| ≤ K1*t^4 := by
    rw [show 1+meanFirst (j 1)*t+meanSecond (j 1) (j 2)*t^2+
        meanThird (j 1) (j 2) (j 3)*t^3=
       1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
        t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024) by
        unfold meanFirst meanSecond meanThird; ring]
    exact hMu.trans (mul_le_mul_of_nonneg_right (by dsimp [K1]; linarith [show 0 ≤ 48*B^4 by positivity]) (by positivity))
  have hSu := shell_normalized_actual_second_third_taylor (n := n) hε hu.1 hds
  have hS : |S-(1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3)| ≤ K1*t^4 := by
    have hh : |S-(1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3)| ≤ 48*B^4*t^4 := by
      simpa only [j,pow_one,t,d,B,S,R,μ] using hSu
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [K1]; linarith) (by positivity))
  exact shell_third_variance_of_actual_moments hu0 hLU hsmall hK1 hMean hS

#print axioms shell_unnormalized_actual_variance_third_taylor_compact

end VarianceRadialError
