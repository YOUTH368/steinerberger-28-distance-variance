/- SPDX-License-Identifier: MIT -/
import ShellActualResidualLipschitz
import ShellVarianceLocalization
import ShellHighDimCoefficient
import ShellLinearRateBridge

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
namespace VarianceRadialError

private def PB (δ a b C : ℝ) : Prop :=
  |a| ≤ C ∧ |b| ≤ C ∧ |a-b| ≤ C*δ

private theorem PB.mono {δ a b C D : ℝ} (hδ : 0 ≤ δ)
    (h : PB δ a b C) (hCD : C ≤ D) : PB δ a b D :=
  ⟨h.1.trans hCD,h.2.1.trans hCD,h.2.2.trans (mul_le_mul_of_nonneg_right hCD hδ)⟩

private theorem PB.const (δ c : ℝ) (hδ : 0 ≤ δ) : PB δ c c |c| :=
  ⟨le_rfl,le_rfl,by rw [sub_self,abs_zero]; positivity⟩

private theorem PB.add {δ a b c d C D : ℝ}
    (h : PB δ a b C) (k : PB δ c d D) : PB δ (a+c) (b+d) (C+D) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.1 k.1),
    (abs_add_le _ _).trans (add_le_add h.2.1 k.2.1),?_⟩
  rw [show a+c-(b+d)=(a-b)+(c-d) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.2.2 k.2.2)

private theorem PB.neg {δ a b C : ℝ} (h : PB δ a b C) : PB δ (-a) (-b) C := by
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  rw [show -a-(-b)=-(a-b) by ring,abs_neg]
  exact h.2.2

private theorem PB.sub {δ a b c d C D : ℝ}
    (h : PB δ a b C) (k : PB δ c d D) : PB δ (a-c) (b-d) (C+D) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

private theorem PB.mul {δ a b c d C D : ℝ} (_hδ : 0≤δ)
    (h : PB δ a b C) (k : PB δ c d D) : PB δ (a*c) (b*d) (2*C*D) := by
  have hC : 0≤C := (abs_nonneg _).trans h.1
  have hD : 0≤D := (abs_nonneg _).trans k.1
  have hCD : 0≤C*D := mul_nonneg hC hD
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.1 k.1 (abs_nonneg _) hC).trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_mul h.2.1 k.2.1 (abs_nonneg _) hC).trans (by linarith)
  · rw [show a*c-b*d=a*(c-d)+d*(a-b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul h.1 k.2.2 (abs_nonneg _) hC
    have h2 := mul_le_mul k.2.1 h.2.2 (abs_nonneg _) hD
    linarith only [h1,h2]

private theorem PB.scale {δ a b C : ℝ} (h : PB δ a b C) (k : ℝ) :
    PB δ (k*a) (k*b) (|k| * C) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.2.1 (abs_nonneg _)
  · rw [show k*a-k*b=k*(a-b) by ring,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)

private theorem PB.div_const {δ a b C t : ℝ} (ht : 0<t)
    (h : PB δ a b (C*t)) : PB δ (a/t) (b/t) C := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; exact h.1
  · rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]; exact h.2.1
  · rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [h.2.2]

private theorem exp_le_three {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Real.exp x ≤ 3 := by
  have hr := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hx.1]; exact hx.2))).2
  have hx2 : x^2≤x := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  linarith only [hr,hx2,hx.2]

private theorem scaledExpPairs {δ t C L M : ℝ} (hδ : 0≤δ) (ht : 0<t)
    (hC : 0≤C) (hsmall : 2*t*C≤1) (hL : 0≤L) (hM : 0≤M)
    (h : PB δ L M C) :
    PB δ (Real.exp (2*t*L)) (Real.exp (2*t*M)) (3+6*C) ∧
    PB δ ((Real.exp (2*t*L)-1)/t) ((Real.exp (2*t*M)-1)/t) (6*C) ∧
    PB δ ((Real.exp (2*t*L)-1-2*t*L)/t^2)
      ((Real.exp (2*t*M)-1-2*t*M)/t^2) (12*C^2) := by
  have hLC : L≤C := le_abs_self L |>.trans h.1
  have hMC : M≤C := le_abs_self M |>.trans h.2.1
  let X := 2*t*L
  let Y := 2*t*M
  let K := 2*t*C
  have hK0 : 0≤K := by dsimp [K]; positivity
  have hX : X∈Icc 0 K := ⟨by dsimp [X]; positivity,
    mul_le_mul_of_nonneg_left hLC (by positivity)⟩
  have hY : Y∈Icc 0 K := ⟨by dsimp [Y]; positivity,
    mul_le_mul_of_nonneg_left hMC (by positivity)⟩
  have hX1 : X∈Icc 0 1 := ⟨hX.1,hX.2.trans hsmall⟩
  have hY1 : Y∈Icc 0 1 := ⟨hY.1,hY.2.trans hsmall⟩
  have ht1 : t≤1 ∨ 1<t := le_or_gt _ _
  have hdist : |X-Y| ≤ 2*t*C*δ := by
    rw [show X-Y=(2*t)*(L-M) by dsimp [X,Y]; ring,abs_mul,
      abs_of_nonneg (by positivity : 0≤2*t)]
    have hh := mul_le_mul_of_nonneg_left h.2.2 (by positivity : 0≤2*t)
    linarith only [hh]
  have hde (x : ℝ) (_ : x∈Icc (0:ℝ) K) : DifferentiableAt ℝ Real.exp x :=
    Real.differentiableAt_exp
  have hbe (x : ℝ) (hx : x∈Icc (0:ℝ) K) : ‖deriv Real.exp x‖≤3 := by
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact exp_le_three ⟨hx.1,hx.2.trans hsmall⟩
  have hdexp : |Real.exp X-Real.exp Y|≤3*|X-Y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hde hbe (convex_Icc _ _) hY hX
  have h0 : (0:ℝ)∈Icc 0 K := ⟨le_rfl,hK0⟩
  have hE (x : ℝ) (hx : x∈Icc (0:ℝ) K) : |Real.exp x-1|≤3*x := by
    simpa only [Real.norm_eq_abs,Real.exp_zero,sub_zero,abs_of_nonneg hx.1] using
      Convex.norm_image_sub_le_of_norm_deriv_le hde hbe (convex_Icc _ _) h0 hx
  have hrem (x : ℝ) (hx : x∈Icc (0:ℝ) K) : |Real.exp x-1-x|≤x^2 :=
    Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hsmall)
  let g (x : ℝ) := Real.exp x-1-x
  have hdg (x : ℝ) : HasDerivAt g (Real.exp x-1) x := by
    change HasDerivAt (fun y : ℝ => Real.exp y-1-y) _ x
    exact ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
  have hbg (x : ℝ) (hx : x∈Icc (0:ℝ) K) : ‖deriv g x‖≤3*K := by
    rw [(hdg x).deriv,Real.norm_eq_abs]
    exact (hE x hx).trans (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
  have hdgLip : |g X-g Y| ≤ 3*K*|X-Y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hdg x).differentiableAt)
        hbg (convex_Icc _ _) hY hX
  have hLip1 : |Real.exp X-Real.exp Y|≤6*t*C*δ := by
    have hh := mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ)≤3)
    linarith only [hdexp,hh]
  have hLip2 : |g X-g Y|≤12*C^2*t^2*δ := by
    have hh := mul_le_mul_of_nonneg_left hdist (show 0≤3*K by positivity)
    dsimp [K] at hh
    linarith only [hdgLip,hh]
  have hP1 : PB δ (Real.exp X-1) (Real.exp Y-1) (6*C*t) := by
    refine ⟨?_,?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_left hX.2 (by norm_num : (0:ℝ)≤3)
      dsimp [K] at hh
      linarith only [hE X hX,hh]
    · have hh := mul_le_mul_of_nonneg_left hY.2 (by norm_num : (0:ℝ)≤3)
      dsimp [K] at hh
      linarith only [hE Y hY,hh]
    · rw [show Real.exp X-1-(Real.exp Y-1)=Real.exp X-Real.exp Y by ring]
      linarith only [hLip1]
  have hP2 : PB δ (g X) (g Y) (12*C^2*t^2) := by
    refine ⟨?_,?_,?_⟩
    · have hh := pow_le_pow_left₀ hX.1 hX.2 2
      dsimp [K] at hh
      dsimp [g]
      nlinarith only [hrem X hX,hh,sq_nonneg (C*t)]
    · have hh := pow_le_pow_left₀ hY.1 hY.2 2
      dsimp [K] at hh
      dsimp [g]
      nlinarith only [hrem Y hY,hh,sq_nonneg (C*t)]
    · exact hLip2
  refine ⟨?_,hP1.div_const ht,hP2.div_const (sq_pos_of_pos ht)⟩
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    linarith [exp_le_three hX1]
  · rw [abs_of_pos (Real.exp_pos _)]
    linarith [exp_le_three hY1]
  · have hh := mul_le_mul_of_nonneg_right
      (show 6*t*C≤3+6*C by linarith) hδ
    exact hLip1.trans hh

#print axioms PB.mul
#print axioms scaledExpPairs

private def aCoeff (j : ℝ) : ℝ := -(j+1/8)
private def bCoeff (j k : ℝ) : ℝ := (3/4)*k-(1/4)*(j*j)+(1/8)*j-15/128
private def cCoeff (j k : ℝ) : ℝ := k-j*j-j+7/16
private def pCoeff (t j k : ℝ) : ℝ := 1+t*aCoeff j+(t*t)*bCoeff j k
private def eCoeff (t j k e f : ℝ) : ℝ :=
  2*f-4*(pCoeff t j k*e)-2*((t*t*t)*(e*e))-4*(aCoeff j*bCoeff j k)-2*(t*(bCoeff j k*bCoeff j k))
private def rCoeff (t j k e f L : ℝ) : ℝ :=
  (1/2)*((Real.exp (2*t*L)-1-2*t*L)/t^2)
    + ((Real.exp (2*t*L)-1)/t)*cCoeff j k + Real.exp (2*t*L)*eCoeff t j k e f

private def aB (C : ℝ) : ℝ := C+1/8
private def bB (C : ℝ) : ℝ := (3/4)*C+(1/4)*(2*C*C)+(1/8)*C+15/128
private def cB (C : ℝ) : ℝ := C+2*C*C+C+7/16
private def pB (C : ℝ) : ℝ := 1+2*1*aB C+2*(2*1*1)*bB C
private def eB (C : ℝ) : ℝ :=
  2*C+4*(2*pB C*C)+2*(2*(2*(2*1*1)*1)*(2*C*C))
      +4*(2*aB C*bB C)+2*(2*1*(2*bB C*bB C))
private def rB (C : ℝ) : ℝ := (1/2)*(12*C^2)+2*(6*C)*cB C+2*(3+6*C)*eB C

private theorem rCoeff_pairBound {δ t C j j' k k' e e' f f' L L' : ℝ}
    (hδ : 0≤δ) (ht : 0<t) (ht1 : t≤1) (hC : 0≤C)
    (hsmall : 2*t*C≤1) (hL : 0≤L) (hL' : 0≤L')
    (hj : PB δ j j' C) (hk : PB δ k k' C)
    (he : PB δ e e' C) (hf : PB δ f f' C)
    (hLpair : PB δ L L' C) :
    PB δ (rCoeff t j k e f L) (rCoeff t j' k' e' f' L') (rB C) := by
  have htP : PB δ t t 1 := (PB.const δ t hδ).mono hδ (by rwa [abs_of_pos ht])
  have h1 : PB δ 1 1 1 := by simpa using PB.const δ 1 hδ
  have h18 : PB δ (1/8) (1/8) (1/8) := by simpa using PB.const δ (1/8) hδ
  have h15128 : PB δ (15/128) (15/128) (15/128) := by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤15/128)] using PB.const δ (15/128) hδ
  have h716 : PB δ (7/16) (7/16) (7/16) := by simpa only [abs_of_nonneg (by norm_num : (0:ℝ)≤7/16)] using PB.const δ (7/16) hδ
  have hA : PB δ (aCoeff j) (aCoeff j') (aB C) := (hj.add h18).neg
  have hB : PB δ (bCoeff j k) (bCoeff j' k') (bB C) := by
    simpa only [bCoeff,bB,abs_of_nonneg (by norm_num : (0:ℝ)≤3/4),
      abs_of_nonneg (by norm_num : (0:ℝ)≤1/4),
      abs_of_nonneg (by norm_num : (0:ℝ)≤1/8)] using
      (((hk.scale (3/4)).sub ((hj.mul hδ hj).scale (1/4))).add (hj.scale (1/8))).sub h15128
  have hC0 : PB δ (cCoeff j k) (cCoeff j' k') (cB C) :=
    (((hk.sub (hj.mul hδ hj)).sub hj).add h716)
  have hP : PB δ (pCoeff t j k) (pCoeff t j' k') (pB C) :=
    (h1.add (htP.mul hδ hA)).add ((htP.mul hδ htP).mul hδ hB)
  have hE : PB δ (eCoeff t j k e f) (eCoeff t j' k' e' f') (eB C) := by
    simpa only [eCoeff,eB,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by norm_num : (0:ℝ)≤4)] using
      ((((hf.scale 2).sub ((hP.mul hδ he).scale 4)).sub
        ((((htP.mul hδ htP).mul hδ htP).mul hδ (he.mul hδ he)).scale 2)).sub
        ((hA.mul hδ hB).scale 4)).sub ((htP.mul hδ (hB.mul hδ hB)).scale 2)
  obtain ⟨hExp,hExp1,hExp2⟩ := scaledExpPairs hδ ht hC hsmall hL hL' hLpair
  simpa only [rCoeff,rB,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] using
    ((hExp2.scale (1/2)).add (hExp1.mul hδ hC0)).add (hExp.mul hδ hE)

private theorem rCoeff_identity {t j k e f L : ℝ} (ht : 0<t) :
    Real.exp (2*t*L)*(2*(1-2*t*j+2*t^2*k+t^3*f)-
      2*(pCoeff t j k+t^3*e)^2) - (t/2+t^2*(cCoeff j k+L)) =
      t^3*rCoeff t j k e f L := by
  unfold rCoeff eCoeff pCoeff aCoeff bCoeff cCoeff
  field_simp [ht.ne']
  ring

#print axioms rCoeff_pairBound
#print axioms rCoeff_identity

private theorem actualMeanRes_abs {n : ℕ} (hn : 2≤n) {u : ℝ} (hu : 0≤u) :
    |normalizedMeanResidual n u|≤100*(1/((n:ℝ)+1))^3 :=
  shell_normalized_actual_mean_taylor hn hu

private theorem actualSecondRes_abs {n : ℕ} {u : ℝ} (hu : 0≤u) :
    |normalizedSecondResidual n u|≤8*(1/((n:ℝ)+1))^3 := by
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v^2
  let μ := volumeShellMeasure (Space n) u (u+1)
  let Q := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2)
  have h := shell_normalized_second_taylor (n := n) hu
  change 0 ≤ 1-(2/d)*J1+(2/d)^2/2*J2-Q ∧
    1-(2/d)*J1+(2/d)^2/2*J2-Q ≤ (2/d)^3 at h
  have he : 2/d=2*t := by dsimp [t]; ring
  rw [he] at h
  change |Q-(1-2*t*J1+2*t^2*J2)|≤8*t^3
  rw [abs_le]
  constructor <;> nlinarith only [h.1,h.2,show 0≤t^3 by dsimp [t,d]; positivity]

private theorem actualRemainder_eq_coeff {n : ℕ} {u : ℝ} (hu : 0≤u) :
    let t : ℝ := 1/((n:ℝ)+1)
    let j := ∫ w in u..u+1, relativeLog u w
    let k := ∫ w in u..u+1, relativeLog u w^2
    actualShellVarianceRemainder n u =
      t^3*rCoeff t j k (normalizedMeanResidual n u/t^3)
        (normalizedSecondResidual n u/t^3) (Real.log (u+1)) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let j := ∫ w in u..u+1, relativeLog u w
  let k := ∫ w in u..u+1, relativeLog u w^2
  let μ := volumeShellMeasure (Space n) u (u+1)
  let R := radius n (u+1)
  let L := Real.log (u+1)
  let M := innerSpaceMean μ μ/(Real.sqrt 2*R)
  let S := (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*R^2)
  let e := normalizedMeanResidual n u/t^3
  let f := normalizedSecondResidual n u/t^3
  have ht : 0<t := by dsimp [t,d]; positivity
  have hR : 0<R := Real.rpow_pos_of_pos (by linarith) _
  have hV : actualShellVariance n u = R^2*(2*S-2*M^2) := by
    unfold actualShellVariance pairDistanceVariance S M
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    field_simp [hR.ne']
    rfl
  have hRexp : R^2 = Real.exp (2*t*L) := by
    change ((u+1)^d⁻¹)^2=_
    rw [← Real.rpow_mul_natCast (show 0≤u+1 by linarith),Real.rpow_def_of_pos (show 0<u+1 by linarith)]
    congr 1
    dsimp [t,L]
    ring
  have hMean : M=pCoeff t j k+t^3*e := by
    dsimp [e,normalizedMeanResidual,pCoeff,aCoeff,bCoeff]
    change M=1+t*(-(j+1/8))+(t*t)*((3/4)*k-(1/4)*(j*j)+(1/8)*j-15/128)+
      t^3*((M-(1-t*(j+1/8)+t^2*(3*k/4-j^2/4+j/8-15/128)))/t^3)
    field_simp [ht.ne']
    ring
  have hSecond : S=1-2*t*j+2*t^2*k+t^3*f := by
    dsimp [f,normalizedSecondResidual]
    change S=1-2*t*j+2*t^2*k+t^3*((S-(1-2*t*j+2*t^2*k))/t^3)
    field_simp [ht.ne']
    ring
  have hc : actualHighDimCoefficient u = cCoeff j k+L := by
    unfold actualHighDimCoefficient cCoeff
    dsimp [j,k,L]
    ring
  have hBase : 1/(2*d)+actualHighDimCoefficient u/d^2 = t/2+t^2*(cCoeff j k+L) := by
    rw [hc]
    dsimp [t]
    ring
  change actualShellVariance n u-(1/(2*d)+actualHighDimCoefficient u/d^2)=t^3*rCoeff t j k e f L
  rw [hV,hRexp,hMean,hSecond,hBase]
  exact rCoeff_identity ht

private theorem log_pair_bound {ε U u v : ℝ} (hε : 0<ε)
    (hu : u∈Icc ε U) (hv : v∈Icc ε U) :
    |Real.log (u+1)-Real.log (v+1)|≤|u-v| := by
  let g (x : ℝ) := Real.log (x+1)
  have hd (x : ℝ) (hx : x∈Icc ε U) : HasDerivAt g (1/(x+1)) x := by
    have hx1 : 0<x+1 := by linarith [hx.1]
    have hf : HasDerivAt (fun y : ℝ => y+1) 1 x := (hasDerivAt_id x).add_const 1
    exact hf.log hx1.ne'
  have hbound (x : ℝ) (hx : x∈Icc ε U) : ‖deriv g x‖≤1 := by
    have hx1 : 0<x+1 := by linarith [hx.1]
    rw [(hd x hx).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(x+1))]
    exact (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1])
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hd x hx).differentiableAt)
    hbound (convex_Icc _ _) hv hu
  simpa only [g,Real.norm_eq_abs,one_mul] using hh

private def lipConst (ε U : ℝ) : ℝ :=
  102+2/ε+4*(1/ε)^2+
    ((12*(4*(1/ε)^2+2*(1/ε)+1)+300)*4*(1/ε))+(8*(1/ε)^3)+U

/-- The true, unscaled variance remainder, after subtraction of the first two
dimension-dependent terms, has Lipschitz constant O(d⁻³) on every fixed
compact interval strictly inside the positive shell parameter domain. -/
theorem actualShellVarianceRemainder_lipschitz_compact
    {ε U : ℝ} (hε : 0<ε) (hU : ε≤U) :
    ∃ K>0, ∃ N : ℕ, ∀ n≥N, ∀ u∈Icc ε U, ∀ v∈Icc ε U,
      |actualShellVarianceRemainder n u-actualShellVarianceRemainder n v| ≤
      K/((n:ℝ)+1)^3*|u-v| := by
  let C := lipConst ε U
  let B := 1/ε
  have hB : 0<B := by dsimp [B]; positivity
  have hU0 : 0<U := hε.trans_le hU
  have hC : 0<C := by unfold C lipConst; positivity
  have hC100 : 100≤C := by
    unfold C lipConst
    have : 0≤((12*(4*B^2+2*B+1)+300)*4*B) := by positivity
    change 100≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤2/ε by positivity,show 0≤4*B^2 by positivity,show 0≤8*B^3 by positivity]
  have hCj : 2/ε≤C := by
    unfold C lipConst
    have : 0≤((12*(4*B^2+2*B+1)+300)*4*B) := by positivity
    change 2/ε≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤4*B^2 by positivity,show 0≤8*B^3 by positivity]
  have hCk : 4*B^2≤C := by
    unfold C lipConst
    have : 0≤((12*(4*B^2+2*B+1)+300)*4*B) := by positivity
    change 4*B^2≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤2/ε by positivity,show 0≤8*B^3 by positivity]
  have hCe : ((12*(4*B^2+2*B+1)+300)*4*B)≤C := by
    unfold C lipConst
    change ((12*(4*B^2+2*B+1)+300)*4*B)≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤2/ε by positivity,show 0≤4*B^2 by positivity,show 0≤8*B^3 by positivity]
  have hCf : 8*B^3≤C := by
    unfold C lipConst
    have : 0≤((12*(4*B^2+2*B+1)+300)*4*B) := by positivity
    change 8*B^3≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤2/ε by positivity,show 0≤4*B^2 by positivity]
  have hCL : U≤C := by
    unfold C lipConst
    have : 0≤((12*(4*B^2+2*B+1)+300)*4*B) := by positivity
    change U≤102+2/ε+4*B^2+((12*(4*B^2+2*B+1)+300)*4*B)+8*B^3+U
    linarith [show 0≤2/ε by positivity,show 0≤4*B^2 by positivity,show 0≤8*B^3 by positivity]
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C+4*B+3)
  refine ⟨rB C,?_ ,N,?_⟩
  · unfold rB eB pB aB bB cB
    positivity
  intro n hn u hu v hv
  let t : ℝ := 1/((n:ℝ)+1)
  let δ := |u-v|
  let j (x : ℝ) := ∫ w in x..x+1, relativeLog x w
  let k (x : ℝ) := ∫ w in x..x+1, relativeLog x w^2
  let e (x : ℝ) := normalizedMeanResidual n x/t^3
  let f (x : ℝ) := normalizedSecondResidual n x/t^3
  let L (x : ℝ) := Real.log (x+1)
  have ht : 0<t := by dsimp [t]; positivity
  have ht1 : t≤1 := by dsimp [t]; apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ : 0≤δ := abs_nonneg _
  have hd : (2*C+4*B+3)<(n:ℝ)+1 := by
    have hh : (N:ℝ)≤n := by exact_mod_cast hn
    linarith only [hN,hh]
  have hn2 : 2≤n := by
    by_contra! hh
    have hh' : (n:ℝ)<2 := by exact_mod_cast hh
    linarith only [hd,hh',hC,hB]
  have hSmall : t*B≤1/4 := by
    dsimp [t]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith only [hd,hC]
  have hSmall2 : 2*t*C≤1 := by
    dsimp [t]
    rw [show 2*(1/((n:ℝ)+1))*C=(2*C)/((n:ℝ)+1) by ring,div_le_one (by positivity)]
    linarith only [hd,hB]
  have hu0 := (hε.trans_le hu.1).le
  have hv0 := (hε.trans_le hv.1).le
  have hjB (x : ℝ) (hx : 0≤x) : 0≤j x ∧ j x≤1 := by
    simpa only [j,pow_one,Nat.factorial_one,Nat.cast_one] using relativeLog_moment_bounds hx 1
  have hkB (x : ℝ) (hx : 0≤x) : 0≤k x ∧ k x≤2 := by
    simpa [k,Nat.factorial_succ] using relativeLog_moment_bounds hx 2
  have hjP : PB δ (j u) (j v) C := by
    refine ⟨?_,?_,?_⟩
    · rw [abs_of_nonneg (hjB u hu0).1]; linarith [(hjB u hu0).2]
    · rw [abs_of_nonneg (hjB v hv0).1]; linarith [(hjB v hv0).2]
    · exact (relativeLog_first_lipschitz hε hu.1 hv.1).trans (mul_le_mul_of_nonneg_right hCj hδ)
  have hkP : PB δ (k u) (k v) C := by
    refine ⟨?_,?_,?_⟩
    · rw [abs_of_nonneg (hkB u hu0).1]; linarith [(hkB u hu0).2]
    · rw [abs_of_nonneg (hkB v hv0).1]; linarith [(hkB v hv0).2]
    · exact (relativeLog_second_lipschitz hε hu.1 hv.1).trans (mul_le_mul_of_nonneg_right hCk hδ)
  have ht3 : 0<t^3 := by positivity
  have heP0 : PB δ (normalizedMeanResidual n u) (normalizedMeanResidual n v) (C*t^3) := by
    refine ⟨?_,?_,?_⟩
    · exact (actualMeanRes_abs hn2 hu0).trans (mul_le_mul_of_nonneg_right hC100 ht3.le)
    · exact (actualMeanRes_abs hn2 hv0).trans (mul_le_mul_of_nonneg_right hC100 ht3.le)
    · exact (normalizedMeanResidual_lipschitz hn2 hε hu.1 hv.1 hSmall).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe ht3.le) hδ)
  have hfP0 : PB δ (normalizedSecondResidual n u) (normalizedSecondResidual n v) (C*t^3) := by
    refine ⟨?_,?_,?_⟩
    · exact (actualSecondRes_abs (n := n) hu0).trans (mul_le_mul_of_nonneg_right (by linarith) ht3.le)
    · exact (actualSecondRes_abs (n := n) hv0).trans (mul_le_mul_of_nonneg_right (by linarith) ht3.le)
    · exact (normalizedSecondResidual_lipschitz (n := n) hε hu.1 hv.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf ht3.le) hδ)
  have heP : PB δ (e u) (e v) C := heP0.div_const ht3
  have hfP : PB δ (f u) (f v) C := hfP0.div_const ht3
  have hLu : 0≤L u := Real.log_nonneg (by linarith)
  have hLv : 0≤L v := Real.log_nonneg (by linarith)
  have hLbound (x : ℝ) (hx : x∈Icc ε U) : L x≤U := by
    change Real.log (x+1)≤U
    have hh := Real.log_le_sub_one_of_pos (show 0<x+1 by linarith [hx.1])
    linarith [hx.2]
  have hLP : PB δ (L u) (L v) C := by
    refine ⟨?_,?_,?_⟩
    · rw [abs_of_nonneg hLu]; exact (hLbound u hu).trans hCL
    · rw [abs_of_nonneg hLv]; exact (hLbound v hv).trans hCL
    · exact (log_pair_bound hε hu hv).trans (by
        have hh := mul_le_mul_of_nonneg_right (show 1≤C by linarith) hδ
        simpa only [one_mul] using hh)
  have hRP := rCoeff_pairBound hδ ht ht1 hC.le hSmall2 hLu hLv hjP hkP heP hfP hLP
  have heu := actualRemainder_eq_coeff (n := n) hu0
  have hev := actualRemainder_eq_coeff (n := n) hv0
  change actualShellVarianceRemainder n u=t^3*rCoeff t (j u) (k u) (e u) (f u) (L u) at heu
  change actualShellVarianceRemainder n v=t^3*rCoeff t (j v) (k v) (e v) (f v) (L v) at hev
  rw [heu,hev,←mul_sub,abs_mul,abs_of_pos ht3]
  have hh := mul_le_mul_of_nonneg_left hRP.2.2 ht3.le
  calc
    _ ≤ t^3*(rB C*δ) := hh
    _ = _ := by dsimp [t,δ]; rw [div_pow,one_pow]; ring

#print axioms actualMeanRes_abs
#print axioms actualSecondRes_abs
#print axioms actualRemainder_eq_coeff
#print axioms actualShellVarianceRemainder_lipschitz_compact

end VarianceRadialError
