/- SPDX-License-Identifier: MIT -/
import ShellThirdLipschitzTransfer
import ShellVarianceScaleTaylor
import ShellMeanThirdResidualLipschitz
import ShellShiftDerivativeComponents
import ShellSecondThirdTaylor

set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellThirdLipschitzTransfer ShellThirdRadialLipschitz ShellMeanThird
namespace VarianceRadialError

theorem controlled_scaled_residual {I : Set ℕ} {J : Set ℝ} {t : ℕ→ℝ}
    {f : ℕ→ℝ→ℝ} {p : ℕ} {A B : ℝ}
    (ht : ∀ n∈I, 0<t n) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ∀ n∈I,∀ u∈J, |f n u| ≤ A*(t n)^p)
    (hLip : ∀ n∈I,∀ u∈J,∀ v∈J,|f n u-f n v| ≤ B*(t n)^p*|u-v|) :
    Controlled I J (fun n u=>f n u/(t n)^p) := by
  refine ⟨max A B,(hA.trans (le_max_left _ _)),?_,?_⟩
  · intro n hn u hu
    rw [abs_div,abs_of_pos (pow_pos (ht n hn) _),div_le_iff₀ (pow_pos (ht n hn) _)]
    exact (hf n hn u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht n hn).le _))
  · intro n hn u hu v hv
    rw [←sub_div,abs_div,abs_of_pos (pow_pos (ht n hn) _),div_le_iff₀ (pow_pos (ht n hn) _)]
    have hh := mul_le_mul_of_nonneg_right (le_max_right A B) (show 0 ≤ (t n)^p*|u-v| from mul_nonneg (pow_nonneg (ht n hn).le _) (abs_nonneg _))
    linarith only [hLip n hn u hu v hv,hh]

theorem relativeLog_third_lipschitz {ε u v : ℝ}
    (hε : 0<ε) (hu : ε ≤ u) (hv : ε ≤ v) :
    |(∫ w in u..u+1,relativeLog u w^3)-(∫ w in v..v+1,relativeLog v w^3)| ≤ 6*(1/ε)^3*|u-v| := by
  let B := 1/ε
  have hB : 0<B := by dsimp [B]; positivity
  have hiu := unitWindow_shiftedLog_integrable (hε.trans_le hu) 3
  have hiv := unitWindow_shiftedLog_integrable (hε.trans_le hv) 3
  rw [←unitWindow_shiftedLog_moment u 3,←unitWindow_shiftedLog_moment v 3,←integral_sub hiu hiv]
  have hp : ∀ᵐ w ∂unitWindow, ‖shiftedLog u w^3-shiftedLog v w^3‖ ≤ 6*B^3*|u-v| := by
    filter_upwards [ae_restrict_mem (μ := volume) (s:=Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have h : w∈Icc (0:ℝ) 1 := ⟨hw.1.le,by simpa using hw.2⟩
    have hL := shiftedLog_box hε hu h
    have hM := shiftedLog_box hε hv h
    have hdiff := shiftedLog_lipschitz hε hu hv h
    let a := shiftedLog u w
    let b := shiftedLog v w
    have ha : 0 ≤ a := hL.1
    have hb : 0 ≤ b := hM.1
    have haB : a ≤ B := hL.2
    have hbB : b ≤ B := hM.2
    have ha2 := pow_le_pow_left₀ ha haB 2
    have hb2 := pow_le_pow_left₀ hb hbB 2
    have hab := mul_le_mul haB hbB hb hB.le
    have hsum : a^2+a*b+b^2 ≤ 3*B^2 := by linarith only [ha2,hb2,hab]
    rw [Real.norm_eq_abs,show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring,abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ a^2+a*b+b^2)]
    have hh := mul_le_mul hdiff hsum (show 0 ≤ a^2+a*b+b^2 by positivity) (show 0 ≤ (2/ε)*|u-v| by positivity)
    change _ ≤ 6*B^3*|u-v|
    have he : 2/ε=2*B := by dsimp [B]; ring
    rw [he] at hh
    linarith only [hh]
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hp

private theorem log_compact_lipschitz {ε U u v : ℝ} (hε : 0<ε)
    (hu : u∈Icc ε U) (hv : v∈Icc ε U) : |Real.log (u+1)-Real.log (v+1)| ≤ |u-v| := by
  let g (x : ℝ) := Real.log (x+1)
  have hd (x : ℝ) (hx : x∈Icc ε U) : HasDerivAt g (1/(x+1)) x := by
    have hx1 : 0<x+1 := by linarith [hx.1]
    have hf : HasDerivAt (fun y : ℝ=>y+1) 1 x := (hasDerivAt_id x).add_const 1
    exact hf.log hx1.ne'
  have hbound (x : ℝ) (hx : x∈Icc ε U) : ‖deriv g x‖ ≤ 1 := by
    have hx1 : 0<x+1 := by linarith [hx.1]
    rw [(hd x hx).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(x+1))]
    exact (div_le_one hx1).mpr (by linarith [hx.1])
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx=>(hd x hx).differentiableAt)
    hbound (convex_Icc _ _) hv hu
  simpa only [g,Real.norm_eq_abs,one_mul] using hh

def expR3 (x : ℝ) := Real.exp x-(1+x+x^2/2)

theorem expR3_hasDerivAt (x : ℝ) :
    HasDerivAt expR3 (Real.exp x-1-x) x := by
  have h := (Real.hasDerivAt_exp x).sub (((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x)).add
    (((hasDerivAt_id' x).pow 2).div_const 2))
  change HasDerivAt expR3 _ x at h
  apply h.congr_deriv
  change Real.exp x-(0+1+2*x^1*1/2)=_
  ring

theorem expR3_lipschitz_scaled {t U L M : ℝ} (ht : 0 ≤ t) (_hU : 0 ≤ U) (hsmall : 2*t*U ≤ 1)
    (hL : L∈Icc 0 U) (hM : M∈Icc 0 U) :
    |expR3 (2*t*L)-expR3 (2*t*M)| ≤ 8*U^2*t^3*|L-M| := by
  let I := Icc (0:ℝ) (2*t*U)
  have hbound (x : ℝ) (hx : x∈I) : ‖deriv expR3 x‖ ≤ (2*t*U)^2 := by
    rw [(expR3_hasDerivAt x).deriv,Real.norm_eq_abs]
    have h := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2.trans hsmall)
    exact h.trans (pow_le_pow_left₀ hx.1 hx.2 2)
  have hIn (x : ℝ) (hx : x∈Icc 0 U) : 2*t*x∈I :=
    ⟨mul_nonneg (by positivity) hx.1,mul_le_mul_of_nonneg_left hx.2 (by positivity)⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _=>(expR3_hasDerivAt x).differentiableAt)
    hbound (convex_Icc _ _) (hIn M hM) (hIn L hL)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show 2*t*L-2*t*M=(2*t)*(L-M) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t)] at h
  linarith only [h]

def radiusThirdResidual (n : ℕ) (u : ℝ) : ℝ :=
  (radius n (u+1))^2-(1+2*Real.log (u+1)*(1/((n:ℝ)+1))+
    2*(Real.log (u+1))^2*(1/((n:ℝ)+1))^2)

theorem radiusThirdResidual_eq_expR3 {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    radiusThirdResidual n u=expR3 (2*(1/((n:ℝ)+1))*Real.log (u+1)) := by
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let L := Real.log (u+1)
  let R := radius n (u+1)
  have hRad : R^2=Real.exp (2*t*L) := by
    change ((u+1)^d⁻¹)^2=_
    rw [←Real.rpow_mul_natCast (show 0 ≤ u+1 by linarith),Real.rpow_def_of_pos (show 0<u+1 by linarith)]
    congr 1
    dsimp [t,L]
    ring
  change R^2-(1+2*L*t+2*L^2*t^2)=expR3 (2*t*L)
  rw [hRad]
  unfold expR3
  ring

theorem radiusThirdResidual_lipschitz {n : ℕ} {ε U u v : ℝ} (hε : 0<ε)
    (hu : u∈Icc ε U) (hv : v∈Icc ε U)
    (hsmall : 2*(1/((n:ℝ)+1))*U ≤ 1) :
    |radiusThirdResidual n u-radiusThirdResidual n v| ≤ 8*U^2*(1/((n:ℝ)+1))^3*|u-v| := by
  let t : ℝ := 1/((n:ℝ)+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hU : 0 ≤ U := hε.le.trans (hu.1.trans hu.2)
  have hL (z : ℝ) (hz : z∈Icc ε U) : Real.log (z+1)∈Icc 0 U := by
    refine ⟨Real.log_nonneg (by linarith [hz.1]),?_⟩
    have h := Real.log_le_sub_one_of_pos (show 0<z+1 by linarith [hz.1])
    linarith [hz.2]
  rw [radiusThirdResidual_eq_expR3 (hε.trans_le hu.1).le,
    radiusThirdResidual_eq_expR3 (hε.trans_le hv.1).le]
  exact (expR3_lipschitz_scaled ht hU hsmall (hL u hu) (hL v hv)).trans
    (mul_le_mul_of_nonneg_left (log_compact_lipschitz hε hu hv) (by positivity))

#print axioms controlled_scaled_residual
#print axioms relativeLog_third_lipschitz
#print axioms expR3_lipschitz_scaled
#print axioms radiusThirdResidual_lipschitz
end VarianceRadialError

namespace VarianceRadialError

/-- Local equivalent coefficient formulas, avoiding another cold all-Mathlib
import. They agree definitionally with the separately verified coefficient
algebra after unfolding. -/
def transferMeanFirst (j : ℝ) : ℝ := -j-1/8
def transferMeanSecond (j k : ℝ) : ℝ := 3*k/4-j^2/4+j/8-15/128
def transferMeanThird (j k m : ℝ) : ℝ := meanThirdMomentCoeff j k m
def transferVarianceSecond (j k : ℝ) : ℝ := k-j^2-j+7/16
def transferVarianceThird (j k m : ℝ) : ℝ :=
  -j^3+5*j^2/4+5*j*k/2-7*j/8-k/4-3*m/2+15/64
def transferUnscaledThird (j k m L : ℝ) : ℝ :=
  transferVarianceThird j k m+2*L*transferVarianceSecond j k+L^2

theorem transfer_variance_coefficient_identity (j k m : ℝ) :
    2*(-2*j-2*transferMeanFirst j)=1/2 ∧
    2*(2*k-2*transferMeanSecond j k-(transferMeanFirst j)^2)=transferVarianceSecond j k ∧
    2*(-4*m/3-2*transferMeanThird j k m-2*transferMeanFirst j*transferMeanSecond j k)=
      transferVarianceThird j k m := by
  unfold transferMeanFirst transferMeanSecond transferMeanThird meanThirdMomentCoeff transferVarianceSecond transferVarianceThird
  constructor
  · ring
  constructor <;> ring

def shellTaylorTime (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def shellLogMoment (k : ℕ) (_ : ℕ) (u : ℝ) : ℝ :=
  ∫ v in u..u+1,relativeLog u v^k
def shellLogScale (_ : ℕ) (u : ℝ) : ℝ := Real.log (u+1)
def shellMeanNormalized (n : ℕ) (u : ℝ) : ℝ :=
  let μ := volumeShellMeasure (Space n) u (u+1)
  innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1))
def shellSecondNormalized (n : ℕ) (u : ℝ) : ℝ :=
  let μ := volumeShellMeasure (Space n) u (u+1)
  (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2)
def shellVarianceNormalized (n : ℕ) (u : ℝ) : ℝ :=
  actualShellVariance n u/(radius n (u+1))^2
def shellRadiusSquared (n : ℕ) (u : ℝ) : ℝ := (radius n (u+1))^2

def shellThirdVarianceResidual (n : ℕ) (u : ℝ) : ℝ :=
  let t := shellTaylorTime n
  let j := shellLogMoment 1 n u
  let k := shellLogMoment 2 n u
  let m := shellLogMoment 3 n u
  let L := shellLogScale n u
  actualShellVariance n u-(t/2+t^2*actualHighDimCoefficient u+t^3*transferUnscaledThird j k m L)

theorem shellTaylorTime_pos (n : ℕ) : 0<shellTaylorTime n := by unfold shellTaylorTime; positivity
theorem shellTaylorTime_le_one (n : ℕ) : shellTaylorTime n  ≤  1 := by
  unfold shellTaylorTime
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem shellVarianceNormalized_eq {n : ℕ} {u : ℝ} (hu : 0  ≤  u) :
    shellVarianceNormalized n u=2*shellSecondNormalized n u-2*(shellMeanNormalized n u)^2 := by
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  have hR : 0<R := Real.rpow_pos_of_pos (by linarith) _
  unfold shellVarianceNormalized shellSecondNormalized shellMeanNormalized actualShellVariance pairDistanceVariance
  dsimp only
  change (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ - innerSpaceMean μ μ^2)/R^2 =
    2*((∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2))-
      2*(innerSpaceMean μ μ/(Real.sqrt 2*R))^2
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  field_simp [hR.ne']

private theorem coefficient_controlled {I : Set ℕ} {J : Set ℝ}
    (hj : Controlled I J (shellLogMoment 1)) (hk : Controlled I J (shellLogMoment 2))
    (hm : Controlled I J (shellLogMoment 3)) :
    Controlled I J (fun n u=>transferMeanFirst (shellLogMoment 1 n u)) ∧
    Controlled I J (fun n u=>transferMeanSecond (shellLogMoment 1 n u) (shellLogMoment 2 n u)) ∧
    Controlled I J (fun n u=>transferMeanThird (shellLogMoment 1 n u) (shellLogMoment 2 n u) (shellLogMoment 3 n u)) ∧
    Controlled I J (fun n u=>transferVarianceSecond (shellLogMoment 1 n u) (shellLogMoment 2 n u)) ∧
    Controlled I J (fun n u=>transferVarianceThird (shellLogMoment 1 n u) (shellLogMoment 2 n u) (shellLogMoment 3 n u)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hj.neg.sub (controlled_const (1/8)))
  · have h := (((hk.const_mul (3/4)).sub ((hj.pow 2).const_mul (1/4))).add (hj.const_mul (1/8))).sub (controlled_const (15/128))
    refine h.congr ?_
    intro n hn u hu
    unfold transferMeanSecond; ring
  · have h := (((((hm.const_mul (-(7/24))).add ((hj.mul hk).const_mul (1/8))).add (hk.const_mul (5/32))).sub
      ((hj.pow 2).const_mul (7/32))).add (hj.const_mul (15/128))).sub (controlled_const (75/1024))
    refine h.congr ?_
    intro n hn u hu
    unfold transferMeanThird meanThirdMomentCoeff; ring
  · exact ((hk.sub (hj.pow 2)).sub hj).add (controlled_const (7/16))
  · have h := (((((((hj.pow 3).neg).add ((hj.pow 2).const_mul (5/4))).add ((hj.mul hk).const_mul (5/2))).sub
      (hj.const_mul (7/8))).sub (hk.const_mul (1/4))).sub (hm.const_mul (3/2))).add (controlled_const (15/64))
    refine h.congr ?_
    intro n hn u hu
    unfold transferVarianceThird; ring

/-- Instantiation of the polynomial transfer to actual normalized geometric
moments and the actual radius, provided their scaled Taylor errors are
uniformly controlled. All three moment and radius identities are explicit
premises so their analytic proofs can be audited separately. -/
theorem actual_variance_third_residual_controlled_of_moments
    {I : Set ℕ} {J : Set ℝ}
    {mErr sErr rErr : ℕ→ℝ→ℝ}
    (hJ : ∀ u∈J, 0  ≤  u)
    (hj : Controlled I J (shellLogMoment 1)) (hk : Controlled I J (shellLogMoment 2))
    (hm : Controlled I J (shellLogMoment 3)) (hL : Controlled I J shellLogScale)
    (hmErr : Controlled I J mErr) (hsErr : Controlled I J sErr) (hrErr : Controlled I J rErr)
    (hM : ∀ n∈I,∀ u∈J,
      let t := shellTaylorTime n
      let j := shellLogMoment 1 n u
      let k := shellLogMoment 2 n u
      let m := shellLogMoment 3 n u
      shellMeanNormalized n u=1+transferMeanFirst j*t+transferMeanSecond j k*t^2+transferMeanThird j k m*t^3+t^4*mErr n u)
    (hS : ∀ n∈I,∀ u∈J,
      let t := shellTaylorTime n
      let j := shellLogMoment 1 n u
      let k := shellLogMoment 2 n u
      let m := shellLogMoment 3 n u
      shellSecondNormalized n u=1+(-2*j)*t+(2*k)*t^2+(-4*m/3)*t^3+t^4*sErr n u)
    (hR : ∀ n∈I,∀ u∈J,
      let t := shellTaylorTime n
      let L := shellLogScale n u
      shellRadiusSquared n u=1+2*L*t+2*L^2*t^2+t^3*rErr n u) :
    Controlled I J (fun n u=>shellThirdVarianceResidual n u/(shellTaylorTime n)^4) := by
  have ht : ∀ n∈I, |shellTaylorTime n|  ≤  1 := by
    intro n hn
    rw [abs_of_pos (shellTaylorTime_pos n)]
    exact shellTaylorTime_le_one n
  obtain ⟨ha,hb,hc,hC2,hC3⟩ := coefficient_controlled hj hk hm
  obtain ⟨vErr,hvErr,hV⟩ := normalized_variance_scaled_residual ht ha hb hc hmErr hsErr hM hS
  have hV' (n : ℕ) (hn : n∈I) (u : ℝ) (hu : u∈J) :
      let t := shellTaylorTime n
      let j := shellLogMoment 1 n u
      let k := shellLogMoment 2 n u
      let m := shellLogMoment 3 n u
      shellVarianceNormalized n u=t/2+transferVarianceSecond j k*t^2+transferVarianceThird j k m*t^3+t^4*vErr n u := by
    dsimp only
    rw [shellVarianceNormalized_eq (hJ u hu), hV n hn u hu]
    obtain ⟨h1,h2,h3⟩ := transfer_variance_coefficient_identity (shellLogMoment 1 n u) (shellLogMoment 2 n u) (shellLogMoment 3 n u)
    rw [h1,h2,h3]
    ring
  obtain ⟨r,hctrl,hr⟩ := unscaled_variance_scaled_residual ht hL hC2 hC3 hrErr hvErr hR hV'
  apply hctrl.congr
  intro n hn u hu
  have hR0 : 0<radius n (u+1) := Real.rpow_pos_of_pos (by linarith [hJ u hu]) _
  have h := hr n hn u hu
  have he : shellRadiusSquared n u*shellVarianceNormalized n u=actualShellVariance n u := by
    unfold shellRadiusSquared shellVarianceNormalized
    field_simp [hR0.ne']
  rw [he] at h
  have hC : transferVarianceSecond (shellLogMoment 1 n u) (shellLogMoment 2 n u)+shellLogScale n u=
      actualHighDimCoefficient u := by
    unfold transferVarianceSecond shellLogMoment shellLogScale actualHighDimCoefficient
    simp only [pow_one]
    ring
  rw [hC] at h
  change actualShellVariance n u=
    shellTaylorTime n/2+actualHighDimCoefficient u*(shellTaylorTime n)^2+
    transferUnscaledThird (shellLogMoment 1 n u) (shellLogMoment 2 n u) (shellLogMoment 3 n u)
      (shellLogScale n u)*(shellTaylorTime n)^3+(shellTaylorTime n)^4*r n u at h
  unfold shellThirdVarianceResidual
  dsimp only
  rw [h]
  field_simp [(shellTaylorTime_pos n).ne']
  ring

#print axioms coefficient_controlled
#print axioms shellVarianceNormalized_eq
#print axioms actual_variance_third_residual_controlled_of_moments
private theorem actual_mean_residual_abs {ε : ℝ} (hε : 0<ε) :
    ∃ K>0,∃ N : ℕ,∀ n ≥ N,∀ u ≥ ε,
      |normalizedMeanThirdResidual n u| ≤ K*(shellTaylorTime n)^4 := by
  obtain ⟨K,hK,N,h⟩ := shell_normalized_actual_mean_third_taylor hε
  refine ⟨K,hK,N,?_⟩
  intro n hn u hu
  let t := shellTaylorTime n
  let j := fun k : ℕ => ∫ w in u..u+1,relativeLog u w^k
  let M := shellMeanNormalized n u
  let P := 1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024)
  have hh : |M-P| ≤ K*t^4 := h n hn u hu
  have he : normalizedMeanThirdResidual n u=M-P := by
    dsimp only [normalizedMeanThirdResidual,normalizedMeanResidual,meanThirdMomentCoeff,shellMeanNormalized,t,j,M,P,shellTaylorTime]
    simp only [pow_one]
    ring
  rw [he]
  exact hh

private theorem actual_second_residual_abs {n : ℕ} {ε u : ℝ} (hε : 0<ε) (hu : ε ≤ u)
    (hd : 2/ε ≤ (n:ℝ)+1) :
    |normalizedSecondThirdResidual n u| ≤ 48*(1/ε)^4*(shellTaylorTime n)^4 := by
  let t := shellTaylorTime n
  let j := fun k : ℕ => ∫ w in u..u+1,relativeLog u w^k
  let S := shellSecondNormalized n u
  let P := 1-2*t*j 1+2*t^2*j 2-(4/3)*t^3*j 3
  have h : |S-P| ≤ 48*(1/ε)^4*t^4 := by
    simpa only [S,P,j,pow_one,t,shellTaylorTime,shellSecondNormalized] using
      shell_normalized_actual_second_third_taylor (n := n) hε hu hd
  have he : normalizedSecondThirdResidual n u=S-P := by
    dsimp only [normalizedSecondThirdResidual,normalizedSecondResidual,shellSecondNormalized,S,P,j,t,shellTaylorTime]
    simp only [pow_one]
    ring
  rw [he]
  exact h

private theorem actual_radius_residual_abs {n : ℕ} {ε U u : ℝ} (hε : 0<ε)
    (hu : u∈Icc ε U) (hsmall : 2*(shellTaylorTime n)*U  ≤  1) :
    |radiusThirdResidual n u|  ≤  32*U^3*(shellTaylorTime n)^3 := by
  let t := shellTaylorTime n
  let L := Real.log (u+1)
  let X := 2*t*L
  have ht := (shellTaylorTime_pos n).le
  have hU : 0  ≤  U := hε.le.trans (hu.1.trans hu.2)
  have hL0 : 0  ≤  L := Real.log_nonneg (by linarith [hu.1])
  have hL : L  ≤  U := by
    have h := Real.log_le_sub_one_of_pos (show 0<u+1 by linarith [hu.1])
    dsimp [L]; linarith [hu.2]
  have hX : 0  ≤  X := by dsimp [X]; positivity
  have hXU : X  ≤  2*t*U := mul_le_mul_of_nonneg_left hL (by positivity)
  have hX1 := hXU.trans hsmall
  have hE := exp_cubic_error (show |X|  ≤  1 by rwa [abs_of_nonneg hX])
  have h4 : X^4  ≤  X^3 := by nlinarith only [mul_nonneg (pow_nonneg hX 3) (sub_nonneg.mpr hX1)]
  have h3 := pow_le_pow_left₀ hX hXU 3
  have h := abs_add_le (Real.exp X-(1+X+X^2/2+X^3/6)) (X^3/6)
  rw [abs_of_nonneg (by positivity : 0  ≤  X^3/6),
    show Real.exp X-(1+X+X^2/2+X^3/6)+X^3/6=expR3 X by unfold expR3; ring] at h
  rw [radiusThirdResidual_eq_expR3 (hε.trans_le hu.1).le]
  change |expR3 X|  ≤  32*U^3*t^3
  nlinarith only [h,hE,h4,h3,pow_nonneg hX 3]

private theorem moment1_controlled {I : Set ℕ} {ε U : ℝ} (hε : 0<ε) :
    Controlled I (Icc ε U) (shellLogMoment 1) := by
  refine ⟨1+2/ε,by positivity,?_,?_⟩
  · intro n hn u hu
    have h := relativeLog_moment_bounds (hε.trans_le hu.1).le 1
    change |∫ v in u..u+1,relativeLog u v ^ 1|  ≤  _
    rw [abs_of_nonneg h.1]
    have hh : (∫ v in u..u+1,relativeLog u v ^ 1)  ≤  1 := by simpa using h.2
    linarith [show 0  ≤  2/ε by positivity]
  · intro n hn u hu v hv
    have h := relativeLog_first_lipschitz hε hu.1 hv.1
    change |(∫ w in u..u+1,relativeLog u w^1)-(∫ w in v..v+1,relativeLog v w^1)|  ≤  _
    simp only [pow_one]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : 2/ε  ≤  1+2/ε) (abs_nonneg _))

private theorem moment2_controlled {I : Set ℕ} {ε U : ℝ} (hε : 0<ε) :
    Controlled I (Icc ε U) (shellLogMoment 2) := by
  refine ⟨2+4*(1/ε)^2,by positivity,?_,?_⟩
  · intro n hn u hu
    have h := relativeLog_moment_bounds (hε.trans_le hu.1).le 2
    change |∫ v in u..u+1,relativeLog u v^2|  ≤  _
    rw [abs_of_nonneg h.1]
    have hh : (∫ v in u..u+1,relativeLog u v^2)  ≤  2 := by simpa [Nat.factorial_succ] using h.2
    linarith [show 0  ≤  4*(1/ε)^2 by positivity]
  · intro n hn u hu v hv
    exact (relativeLog_second_lipschitz hε hu.1 hv.1).trans
      (mul_le_mul_of_nonneg_right (by linarith : 4*(1/ε)^2  ≤  2+4*(1/ε)^2) (abs_nonneg _))

private theorem moment3_controlled {I : Set ℕ} {ε U : ℝ} (hε : 0<ε) :
    Controlled I (Icc ε U) (shellLogMoment 3) := by
  refine ⟨6+6*(1/ε)^3,by positivity,?_,?_⟩
  · intro n hn u hu
    have h := relativeLog_moment_bounds (hε.trans_le hu.1).le 3
    change |∫ v in u..u+1,relativeLog u v^3|  ≤  _
    rw [abs_of_nonneg h.1]
    have hh : (∫ v in u..u+1,relativeLog u v^3)  ≤  6 := by simpa [Nat.factorial_succ] using h.2
    linarith [show 0  ≤  6*(1/ε)^3 by positivity]
  · intro n hn u hu v hv
    exact (relativeLog_third_lipschitz hε hu.1 hv.1).trans
      (mul_le_mul_of_nonneg_right (by linarith : 6*(1/ε)^3  ≤  6+6*(1/ε)^3) (abs_nonneg _))

private theorem logScale_controlled {I : Set ℕ} {ε U : ℝ}
    (hε : 0<ε) (hεU : ε  ≤  U) : Controlled I (Icc ε U) shellLogScale := by
  have hU : 0<U := hε.trans_le hεU
  refine ⟨1+U,by positivity,?_,?_⟩
  · intro n hn u hu
    change |Real.log (u+1)|  ≤  _
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [hu.1]))]
    have h := Real.log_le_sub_one_of_pos (show 0<u+1 by linarith [hu.1])
    linarith [hu.2]
  · intro n hn u hu v hv
    let g (w : ℝ) := Real.log (w+1)
    have hd (w : ℝ) (hw : w∈Icc ε U) : HasDerivAt g (1/(w+1)) w := by
      have hw1 : 0<w+1 := by linarith [hw.1]
      have hf : HasDerivAt (fun x : ℝ=>x+1) 1 w := (hasDerivAt_id w).add_const 1
      exact hf.log hw1.ne'
    have hb (w : ℝ) (hw : w∈Icc ε U) : ‖deriv g w‖  ≤  1 := by
      have hw1 : 0<w+1 := by linarith [hw.1]
      rw [(hd w hw).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0  ≤  1/(w+1))]
      exact (div_le_one hw1).mpr (by linarith [hw.1])
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw=>(hd w hw).differentiableAt) hb (convex_Icc _ _) hv hu
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at h
    exact h.trans (by have hh:=mul_le_mul_of_nonneg_right (show 1  ≤  1+U by linarith) (abs_nonneg (u-v)); simpa using hh)

/-- The actual third-order unscaled variance remainder is locally uniformly
Lipschitz of order d⁻⁴ on any fixed positive compact shell family. -/
theorem actualShellThirdVarianceResidual_lipschitz_compact {ε U : ℝ}
    (hε : 0<ε) (hU : ε  ≤  U) :
    ∃ K>0, ∃ N : ℕ,∀ n  ≥  N,∀ u∈Icc ε U,∀ v∈Icc ε U,
      |shellThirdVarianceResidual n u-shellThirdVarianceResidual n v|  ≤  K*(shellTaylorTime n)^4*|u-v| := by
  obtain ⟨Km,hKm,Nm,hMabs⟩ := actual_mean_residual_abs hε
  let B := 1/ε
  have hB : 0<B := by dsimp [B]; positivity
  have hU0 : 0<U := hε.trans_le hU
  obtain ⟨N,hN⟩ := exists_nat_gt ((Nm:ℝ)+4*B+2*U+3)
  let I := Ici N
  let J := Icc ε U
  let t := shellTaylorTime
  have hNprop (n : ℕ) (hn : n∈I) :
      Nm  ≤  n ∧ 2  ≤  n ∧ (t n)*B  ≤  1/4 ∧ 2*B  ≤  (n:ℝ)+1 ∧ 2*t n*U  ≤  1 := by
    have hNn : (N:ℝ)  ≤  n := by exact_mod_cast hn
    have hNm : (Nm:ℝ)  ≤  n := by linarith only [hNn,hN,hB,hU0]
    have h2 : (2:ℝ)  ≤  n := by linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α:=ℝ) Nm]
    have hd : 0<(n:ℝ)+1 := by positivity
    refine ⟨by exact_mod_cast hNm,by exact_mod_cast h2,?_,?_,?_⟩
    · dsimp [t,shellTaylorTime]
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd]
      linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α:=ℝ) Nm]
    · linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α:=ℝ) Nm]
    · dsimp [t,shellTaylorTime]
      rw [show 2*(1/((n:ℝ)+1))*U=(2*U)/((n:ℝ)+1) by ring,div_le_one hd]
      linarith only [hNn,hN,hB,hU0,Nat.cast_nonneg (α:=ℝ) Nm]
  let mErr n u := normalizedMeanThirdResidual n u/(t n)^4
  let sErr n u := normalizedSecondThirdResidual n u/(t n)^4
  let rErr n u := radiusThirdResidual n u/(t n)^3
  have hmCtrl : Controlled I J mErr := by
    apply controlled_scaled_residual (A:=Km) (B:=(2*fullLipConstant B+300)*4*B) (p:=4)
      (fun n _=>shellTaylorTime_pos n) hKm.le (by have h:=fullLipConstant_nonneg hB.le; positivity)
    · intro n hn u hu
      exact hMabs n (hNprop n hn).1 u hu.1
    · intro n hn u hu v hv
      exact normalizedMeanThirdResidual_lipschitz (hNprop n hn).2.1 hε hu.1 hv.1 (hNprop n hn).2.2.1
  have hsCtrl : Controlled I J sErr := by
    apply controlled_scaled_residual (A:=48*B^4) (B:=128*B^4) (p:=4)
      (fun n _=>shellTaylorTime_pos n) (by positivity) (by positivity)
    · intro n hn u hu
      exact actual_second_residual_abs hε hu.1 (by have h := (hNprop n hn).2.2.2.1; dsimp [B] at h; linarith only [h,show 2*(1/ε)=2/ε by ring])
    · intro n hn u hu v hv
      exact normalizedSecondThirdResidual_lipschitz hε hu.1 hv.1
        ((hNprop n hn).2.2.1.trans (by norm_num))
  have hrCtrl : Controlled I J rErr := by
    apply controlled_scaled_residual (A:=32*U^3) (B:=8*U^2) (p:=3)
      (fun n _=>shellTaylorTime_pos n) (by positivity) (by positivity)
    · intro n hn u hu
      exact actual_radius_residual_abs hε hu (hNprop n hn).2.2.2.2
    · intro n hn u hu v hv
      exact radiusThirdResidual_lipschitz hε hu hv (hNprop n hn).2.2.2.2
  have hM (n : ℕ) (hn : n∈I) (u : ℝ) (hu : u∈J) :
      let t := shellTaylorTime n
      let j := shellLogMoment 1 n u
      let k := shellLogMoment 2 n u
      let m := shellLogMoment 3 n u
      shellMeanNormalized n u=1+transferMeanFirst j*t+transferMeanSecond j k*t^2+transferMeanThird j k m*t^3+t^4*mErr n u := by
    dsimp only
    have he : (t n)^4*mErr n u=normalizedMeanThirdResidual n u := by dsimp [mErr]; field_simp [show t n≠0 from (shellTaylorTime_pos n).ne']
    rw [he]
    unfold normalizedMeanThirdResidual normalizedMeanResidual meanThirdMomentCoeff shellMeanNormalized
      shellLogMoment transferMeanFirst transferMeanSecond transferMeanThird shellTaylorTime
    unfold meanThirdMomentCoeff
    dsimp only
    simp only [pow_one]
    ring
  have hS (n : ℕ) (hn : n∈I) (u : ℝ) (hu : u∈J) :
      let t := shellTaylorTime n
      let j := shellLogMoment 1 n u
      let k := shellLogMoment 2 n u
      let m := shellLogMoment 3 n u
      shellSecondNormalized n u=1+(-2*j)*t+(2*k)*t^2+(-4*m/3)*t^3+t^4*sErr n u := by
    dsimp only
    have he : (t n)^4*sErr n u=normalizedSecondThirdResidual n u := by dsimp [sErr]; field_simp [show t n≠0 from (shellTaylorTime_pos n).ne']
    rw [he]
    unfold normalizedSecondThirdResidual normalizedSecondResidual shellSecondNormalized shellLogMoment shellTaylorTime
    dsimp only
    simp only [pow_one]
    ring
  have hR (n : ℕ) (hn : n∈I) (u : ℝ) (hu : u∈J) :
      let t := shellTaylorTime n
      let L := shellLogScale n u
      shellRadiusSquared n u=1+2*L*t+2*L^2*t^2+t^3*rErr n u := by
    dsimp only
    have he : (t n)^3*rErr n u=radiusThirdResidual n u := by dsimp [rErr]; field_simp [show t n≠0 from (shellTaylorTime_pos n).ne']
    rw [he]
    unfold radiusThirdResidual shellRadiusSquared shellLogScale shellTaylorTime
    ring
  have hCtrl := actual_variance_third_residual_controlled_of_moments (I:=I) (J:=J)
    (fun u hu=>(hε.trans_le hu.1).le) (moment1_controlled hε) (moment2_controlled hε)
    (moment3_controlled hε) (logScale_controlled hε hU) hmCtrl hsCtrl hrCtrl hM hS hR
  obtain ⟨K,hK,_,hLip⟩ := hCtrl
  refine ⟨K+1,by positivity,N,?_⟩
  intro n hn u hu v hv
  have h := hLip n hn u hu v hv
  rw [←sub_div,abs_div,abs_of_pos (pow_pos (shellTaylorTime_pos n) _),
    div_le_iff₀ (pow_pos (shellTaylorTime_pos n) _)] at h
  have hh := mul_le_mul_of_nonneg_right (show K  ≤  K+1 by linarith)
    (show 0  ≤  (shellTaylorTime n)^4*|u-v| by positivity)
  linarith only [h,hh]

#print axioms actualShellThirdVarianceResidual_lipschitz_compact
end VarianceRadialError
