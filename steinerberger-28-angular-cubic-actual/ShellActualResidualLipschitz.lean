import AngularDerivativeActual
import RadialDerivative
import ShellCubicLogTaylor
import ShellMeanWindow
import ShellMeanActualTaylor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
noncomputable section
open Set MeasureTheory VarianceCut DistanceVariancePolar VarianceSphereHeight
open VarianceAngularDerivative ShellMeanRadialDerivative ShellMeanAngular
namespace VarianceRadialError

def shiftedLog (u w : ℝ) : ℝ := relativeLog u (u+w)

theorem shiftedLog_box {ε u w : ℝ} (hε : 0 < ε) (hu : ε ≤ u)
    (hw : w ∈ Icc 0 1) : shiftedLog u w ∈ Icc 0 (1/ε) := by
  have hu0 : 0 < u := hε.trans_le hu
  have hden : 0 < u+w := by linarith [hw.1]
  unfold shiftedLog relativeLog
  refine ⟨Real.log_nonneg ((one_le_div hden).mpr (by linarith [hw.2])),?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < (u+1)/(u+w) by positivity)
  have hDiv : (u+1)/(u+w)-1 = (1-w)/(u+w) := by field_simp [hden.ne']; ring
  rw [hDiv] at h
  apply h.trans
  apply (div_le_div_iff₀ hden hε).mpr
  nlinarith [hw.1,mul_nonneg hε.le hw.1]

theorem shiftedLog_hasDerivAt {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    HasDerivAt (fun u => shiftedLog u w) ((u+1)⁻¹-(u+w)⁻¹) u := by
  have h1 := ((hasDerivAt_id' u).add_const 1).log (by positivity : u+1 ≠ 0)
  have h2 := ((hasDerivAt_id' u).add_const w).log (by positivity : u+w ≠ 0)
  have h := h1.sub h2
  have h' : HasDerivAt (fun u => Real.log (u+1)-Real.log (u+w)) ((u+1)⁻¹-(u+w)⁻¹) u := by
    change HasDerivAt (fun u => Real.log (u+1)-Real.log (u+w)) _ u at h
    simpa [one_div] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  have hv0 : 0 < v := hv
  exact Real.log_div (by positivity) (by positivity)

theorem shiftedLog_lipschitz {ε u v w : ℝ} (hε : 0 < ε)
    (hu : ε ≤ u) (hv : ε ≤ v) (hw : w ∈ Icc 0 1) :
    |shiftedLog u w-shiftedLog v w| ≤ (2/ε)*|u-v| := by
  let I := Ici ε
  have hD (x : ℝ) (hx : x ∈ I) : DifferentiableAt ℝ (fun x => shiftedLog x w) x :=
    (shiftedLog_hasDerivAt (hε.trans_le hx) hw.1).differentiableAt
  have hBound (x : ℝ) (hx : x ∈ I) : ‖deriv (fun x => shiftedLog x w) x‖ ≤ 2/ε := by
    have hx0 : 0 < x := hε.trans_le hx
    rw [(shiftedLog_hasDerivAt hx0 hw.1).deriv,Real.norm_eq_abs]
    have hxε : ε ≤ x := hx
    have h1 : (x+1)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (by linarith [hxε])
    have h2 : (x+w)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (by linarith [hxε,hw.1])
    rw [abs_le,div_eq_mul_inv]
    constructor <;> linarith [(inv_nonneg.mpr (show 0 ≤ x+1 by linarith)),
      (inv_nonneg.mpr (show 0 ≤ x+w by linarith [hw.1]))]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hD hBound (convex_Ici _) hv hu
  simpa only [Real.norm_eq_abs] using h

def angularError (n : ℕ) (z : ℝ) : ℝ :=
  (∫ c, Real.sqrt (1-sechArg z*c) ∂ActualSphereAngle.angleLaw n) -
    cubic ((n:ℝ)+1) (sechArg z)

theorem angularError_bound {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    |angularError n z| ≤ 105/(4*(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7))) := by
  have hB : |sechArg z| ≤ 1 := by
    have h := sechArg_bound z
    rw [abs_of_pos h.1]
    exact h.2
  have h := ActualSphereAngle.angular_factor_mean_cubic hn hB
  dsimp only at h
  unfold angularError
  have hc := (sechArg_bound z).1
  have hp : (sechArg z)^8 ≤ 1 := by simpa using pow_le_pow_left₀ hc.le (sechArg_bound z).2 8
  have h1 : 0 ≤ (cubic ((n:ℝ)+1) (sechArg z)) -
      (∫ c, Real.sqrt (1-sechArg z*c) ∂ActualSphereAngle.angleLaw n) := h.1
  rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp h1)),neg_sub]
  have h2 := h.2
  change cubic ((n:ℝ)+1) (sechArg z) -
      (∫ c, Real.sqrt (1-sechArg z*c) ∂ActualSphereAngle.angleLaw n) ≤ _ at h2
  rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring,show (n:ℝ)+1+4=(n:ℝ)+5 by ring,
    show (n:ℝ)+1+6=(n:ℝ)+7 by ring] at h2
  exact h2.trans (div_le_div_of_nonneg_right (by linarith [hp]) (by positivity))

theorem angularError_lipschitz {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    |angularError n x-angularError n y| ≤
      210*|x-y|/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)) := by
  have h := actual_angular_mean_cubic_residual_lipschitz hn x y
  dsimp only at h
  rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring,show (n:ℝ)+1+4=(n:ℝ)+5 by ring,
    show (n:ℝ)+1+6=(n:ℝ)+7 by ring] at h
  exact h

private theorem zeroAngle_bounded {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < zeroAngle a b ∧ zeroAngle a b ≤ 1 := by
  refine ⟨zeroAngle_pos a b,?_⟩
  unfold zeroAngle
  rw [Real.sqrt_le_one]
  have h1 : Real.exp (-(2*a)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h2 : Real.exp (-(2*b)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  linarith

private theorem zeroAngle_lipschitz_first {h a a' b : ℝ} (hh : h ≤ 1/4)
    (ha : a ∈ Icc 0 h) (ha' : a' ∈ Icc 0 h) (hb : b ∈ Icc 0 h) :
    |zeroAngle a b-zeroAngle a' b| ≤ 3*|a-a'| := by
  let I := Icc (0:ℝ) h
  have hD (x : ℝ) (_ : x ∈ I) : DifferentiableAt ℝ (fun x => zeroAngle x b) x :=
    (zeroAngle_hasDerivAt x b).differentiableAt
  have hBound (x : ℝ) (hx : x ∈ I) : ‖deriv (fun x => zeroAngle x b) x‖ ≤ 3 := by
    rw [(zeroAngle_hasDerivAt x b).deriv,Real.norm_eq_abs]
    have hs0 : 0 ≤ x+b := add_nonneg hx.1 hb.1
    have hs1 : x+b ≤ 1/2 := by linarith [hx.2,hb.2]
    have h := zeroAngle_derivative_remainder hx.1 hb.1 hs1
    have hQ : |-1/2+x-(x+b)/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hb.1]
    have he : zeroAngleDeriv x b =
      (zeroAngleDeriv x b-(-1/2+x-(x+b)/4))+(-1/2+x-(x+b)/4) := by ring
    rw [he]
    have hsq := pow_le_pow_left₀ hs0 hs1 2
    exact (abs_add_le _ _).trans (by linarith only [h,hQ,hsq])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hD hBound (convex_Icc _ _) ha' ha
  simpa only [Real.norm_eq_abs] using h

private theorem zeroAngle_lipschitz_box {h a a' b b' : ℝ} (hh : h ≤ 1/4)
    (ha : a ∈ Icc 0 h) (ha' : a' ∈ Icc 0 h)
    (hb : b ∈ Icc 0 h) (hb' : b' ∈ Icc 0 h) :
    |zeroAngle a b-zeroAngle a' b'| ≤ 3*(|a-a'|+|b-b'|) := by
  have hsymm (a b : ℝ) : zeroAngle a b = zeroAngle b a := by unfold zeroAngle; rw [add_comm]
  have h1 := zeroAngle_lipschitz_first hh ha ha' hb
  have h2 := zeroAngle_lipschitz_first hh hb hb' ha'
  rw [hsymm b a',hsymm b' a'] at h2
  rw [show zeroAngle a b-zeroAngle a' b'=(zeroAngle a b-zeroAngle a' b)+(zeroAngle a' b-zeroAngle a' b') by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

def angularCorrection (n : ℕ) (a b : ℝ) : ℝ :=
  zeroAngle a b * angularError n (b-a)

theorem angularCorrection_lipschitz_box {n : ℕ} (hn : 2 ≤ n)
    {h a a' b b' : ℝ} (hh : h ≤ 1/4)
    (ha : a ∈ Icc 0 h) (ha' : a' ∈ Icc 0 h)
    (hb : b ∈ Icc 0 h) (hb' : b' ∈ Icc 0 h) :
    |angularCorrection n a b-angularCorrection n a' b'| ≤
      300*(|a-a'|+|b-b'|)/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)) := by
  let D : ℝ := ((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)
  let H := |a-a'|+|b-b'|
  have hD : 0 < D := by dsimp [D]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h1 := angularError_lipschitz hn (b-a) (b'-a')
  have h2 := angularError_bound hn (b'-a')
  have h3 := zeroAngle_lipschitz_box hh ha ha' hb hb'
  have hF := zeroAngle_bounded ha.1 hb.1
  have hDiff : |(b-a)-(b'-a')| ≤ H := by
    rw [show (b-a)-(b'-a')=(b-b')-(a-a') by ring]
    exact (abs_sub _ _).trans_eq (by dsimp [H]; ring)
  have h1' : |angularError n (b-a)-angularError n (b'-a')| ≤ 210*H/D :=
    h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiff (by norm_num)) hD.le)
  have h2' : |angularError n (b'-a')| ≤ 105/(4*D) := h2
  unfold angularCorrection
  rw [show zeroAngle a b*angularError n (b-a)-zeroAngle a' b'*angularError n (b'-a') =
    zeroAngle a b*(angularError n (b-a)-angularError n (b'-a'))+
      (zeroAngle a b-zeroAngle a' b')*angularError n (b'-a') by ring]
  calc
    _ ≤ |zeroAngle a b*(angularError n (b-a)-angularError n (b'-a'))|+
      |(zeroAngle a b-zeroAngle a' b')*angularError n (b'-a')| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_pos hF.1]
      have hh1 := mul_le_mul hF.2 h1' (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      have hh2 := mul_le_mul h3 h2' (abs_nonneg _) (show 0≤3*H by positivity)
      change _ ≤ 300*H/D
      have h3' : 3*H*(105/(4*D))≤90*H/D := by
        rw [show 3*H*(105/(4*D))=(315/4)*H/D by ring]
        exact div_le_div_of_nonneg_right (by linarith) hD.le
      change |zeroAngle a b-zeroAngle a' b'| * |angularError n (b'-a')| ≤ 3*H*(105/(4*D)) at hh2
      have hh2' := hh2.trans h3'
      calc
        _ ≤ 1*(210*H/D)+90*H/D := add_le_add hh1 hh2'
        _ = _ := by ring

def fullMeanResidual (n : ℕ) (a b : ℝ) :=
  kernelResidual (1/((n:ℝ)+1)) a b+angularCorrection n a b

/-- The actual normalized mean residual is uniformly O(t³)-Lipschitz
in the bounded logarithmic radius variables. -/
theorem fullMeanResidual_lipschitz_scaled {n : ℕ} (hn : 2 ≤ n)
    {B L L' M M' : ℝ} (hB : (1/((n:ℝ)+1))*B ≤ 1/4)
    (hL : L ∈ Icc 0 B) (hL' : L' ∈ Icc 0 B)
    (hM : M ∈ Icc 0 B) (hM' : M' ∈ Icc 0 B) :
    let t : ℝ := 1/((n:ℝ)+1)
    |fullMeanResidual n (t*L) (t*M)-fullMeanResidual n (t*L') (t*M')| ≤
      (12*(4*B^2+2*B+1)+300)*t^3*(|L-L'|+|M-M'|) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let D := d*(d+2)*(d+4)*(d+6)
  let H := |L-L'|+|M-M'|
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by dsimp [d]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hd).mpr hd1
  have hDd : d^2 ≤ D := by
    have h1 : d^2 ≤ d^4 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr (show 1≤d^2 by nlinarith))]
    dsimp [D]
    nlinarith [h1,pow_nonneg hd.le 3,sq_nonneg d]
  have hD : 0 < D := by dsimp [D]; positivity
  have h1 := kernelResidual_lipschitz_scaled_box ht ht1 hB hL hL' hM hM'
  have hm (x : ℝ) (hx : x ∈ Icc 0 B) : t*x ∈ Icc 0 (t*B) :=
    ⟨mul_nonneg ht hx.1,mul_le_mul_of_nonneg_left hx.2 ht⟩
  have h2 := angularCorrection_lipschitz_box hn hB (hm L hL) (hm L' hL') (hm M hM) (hm M' hM')
  rw [show t*L-t*L'=t*(L-L') by ring,show t*M-t*M'=t*(M-M') by ring,abs_mul,abs_mul,abs_of_nonneg ht] at h2
  change |angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')| ≤
    300*(t*|L-L'|+t*|M-M'|)/(((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)) at h2
  have hDeq : (((n:ℝ)+1)*((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7))=D := by dsimp [D,d]; ring
  rw [hDeq] at h2
  have h2' : |angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')| ≤ 300*t^3*H := by
    refine h2.trans ?_
    calc
      _ = 300*t*H/D := by dsimp [H]; ring
      _ ≤ 300*t*H/d^2 := div_le_div_of_nonneg_left (by dsimp [H]; positivity) (sq_pos_of_pos hd) hDd
      _ = _ := by dsimp [t]; ring
  change |kernelResidual t (t*L) (t*M)+angularCorrection n (t*L) (t*M)-
      (kernelResidual t (t*L') (t*M')+angularCorrection n (t*L') (t*M'))| ≤
      (12*(4*B^2+2*B+1)+300)*t^3*H
  rw [show kernelResidual t (t*L) (t*M)+angularCorrection n (t*L) (t*M)-
      (kernelResidual t (t*L') (t*M')+angularCorrection n (t*L') (t*M')) =
      (kernelResidual t (t*L) (t*M)-kernelResidual t (t*L') (t*M'))+
      (angularCorrection n (t*L) (t*M)-angularCorrection n (t*L') (t*M')) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2'])

#print axioms shiftedLog_box
#print axioms shiftedLog_hasDerivAt
#print axioms shiftedLog_lipschitz
#print axioms angularCorrection_lipschitz_box
#print axioms fullMeanResidual_lipschitz_scaled
end VarianceRadialError

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open MeasureTheory Set ShellMeanRadialDerivative
namespace ShellMeanQuadraticIntegral

theorem quadratic_integrable_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (L : α → ℝ)
    (hi1 : Integrable L μ) (hi2 : Integrable (fun x => L x^2) μ) (t : ℝ) :
    let J1 := ∫ x, L x ∂μ
    let J2 := ∫ x, L x^2 ∂μ
    Integrable (fun p : α×α => quadraticKernel t (t*L p.1) (t*L p.2)) (μ.prod μ) ∧
    (∫ p : α×α, quadraticKernel t (t*L p.1) (t*L p.2) ∂μ.prod μ) =
      1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128) := by
  dsimp only
  let A (p : α×α) := L p.1+L p.2
  let B (p : α×α) := L p.1^2+L p.2^2
  let C (p : α×α) := L p.1*L p.2
  let D := 1-t/8-15*t^2/128
  let E := -t/2+t^2/16
  let F := 3*t^2/8
  let G := t^2/4
  have he : (fun p : α×α => quadraticKernel t (t*L p.1) (t*L p.2)) =
      fun p => D+E*A p+F*B p-G*C p := by
    funext p; dsimp [quadraticKernel,A,B,C,D,E,F,G]; ring
  have hA : Integrable A (μ.prod μ) := (hi1.comp_fst μ).add (hi1.comp_snd μ)
  have hB : Integrable B (μ.prod μ) := (hi2.comp_fst μ).add (hi2.comp_snd μ)
  have hC : Integrable C (μ.prod μ) := by simpa only [C,smul_eq_mul] using hi1.smul_prod hi1
  have hAVal : ∫ p, A p ∂μ.prod μ = 2*(∫ x, L x ∂μ) := by
    unfold A
    rw [integral_add (hi1.comp_fst μ) (hi1.comp_snd μ),integral_fun_fst,integral_fun_snd]
    simp [Measure.real]
    ring
  have hBVal : ∫ p, B p ∂μ.prod μ = 2*(∫ x, L x^2 ∂μ) := by
    unfold B
    erw [integral_add (hi2.comp_fst μ) (hi2.comp_snd μ),integral_fun_fst (fun x=>L x^2),integral_fun_snd (fun x=>L x^2)]
    simp [Measure.real]
    ring
  have hCVal : ∫ p, C p ∂μ.prod μ = (∫ x, L x ∂μ)^2 := by
    unfold C
    rw [integral_prod_mul L L]
    ring
  refine ⟨?_,?_⟩
  · rw [he]
    exact (((integrable_const _).add (hA.const_mul E)).add (hB.const_mul F)).sub (hC.const_mul G)
  · erw [he,integral_sub (((integrable_const _).add (hA.const_mul E)).add (hB.const_mul F)) (hC.const_mul G),
      integral_add ((integrable_const _).add (hA.const_mul E)) (hB.const_mul F),
      integral_add (integrable_const _) (hA.const_mul E),
      integral_const D,integral_const_mul E A,integral_const_mul F B,integral_const_mul G C,hAVal,hBVal,hCVal]
    simp [Measure.real]
    dsimp [D,E,F,G]
    ring

#print axioms quadratic_integrable_integral
end ShellMeanQuadraticIntegral

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric VarianceCut DistanceVariancePolar VarianceSphereHeight
open VarianceAngularDerivative ShellMeanRadialDerivative ShellMeanAngular
namespace VarianceRadialError

/-- Exact normalized actual shell-distance kernel in positive radial volume
coordinates, split into its quadratic expansion and full residual. -/
theorem shell_actual_kernel_normalized_residual {n : ℕ} {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w) :
    let d : ℝ := (n:ℝ)+1
    let t := 1/d
    let a := t*relativeLog u v
    let b := t*relativeLog u w
    angularVolumeKernel (Space n) v w/(Real.sqrt 2*radius n (u+1)) =
      quadraticKernel t a b+fullMeanResidual n a b := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  let a := t*relativeLog u v
  let b := t*relativeLog u w
  let R := radius n (u+1)
  let r := radius n v
  let s := radius n w
  let ea := Real.exp (-a)
  let eb := Real.exp (-b)
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < R := Real.rpow_pos_of_pos (by linarith) _
  have hr : 0 < r := Real.rpow_pos_of_pos hv _
  have hs : 0 < s := Real.rpow_pos_of_pos hw _
  have hre : r=R*ea := by
    have h := radius_eq_relativeExp (n := n) hu hv
    have he : -relativeLog u v/((n:ℝ)+1) = -a := by dsimp [a,t,d]; ring
    rw [he] at h
    exact h
  have hse : s=R*eb := by
    have h := radius_eq_relativeExp (n := n) hu hw
    have he : -relativeLog u w/((n:ℝ)+1) = -b := by dsimp [b,t,d]; ring
    rw [he] at h
    exact h
  have ha : 0 < ea := Real.exp_pos _
  have hb : 0 < eb := Real.exp_pos _
  have hRatio : 2*r*s/(r^2+s^2) = sechArg (b-a) := by
    rw [hre,hse,show 2*(R*ea)*(R*eb)/((R*ea)^2+(R*eb)^2)=2*ea*eb/(ea^2+eb^2) by
      field_simp [hR.ne',show ea^2+eb^2 ≠ 0 by positivity]]
    have h := ratio_exp_eq_inv_cosh (-a) (-b)
    change 2*ea*eb/(ea^2+eb^2) = _
    rw [h]
    unfold sechArg
    congr 2
    ring
  have hA : Real.exp (-(2*a)) = ea^2 := by dsimp [ea]; rw [pow_two,← Real.exp_add]; congr 1; ring
  have hB : Real.exp (-(2*b)) = eb^2 := by dsimp [eb]; rw [pow_two,← Real.exp_add]; congr 1; ring
  have hF : Real.sqrt (r^2+s^2)/(Real.sqrt 2*R) = zeroAngle a b := by
    rw [hre,hse,show (R*ea)^2+(R*eb)^2=R^2*(ea^2+eb^2) by ring,
      Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le]
    unfold zeroAngle
    rw [hA,hB,Real.sqrt_div (by positivity : 0≤ea^2+eb^2)]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hR.ne',h2.ne']
  have hAngular : angularVolumeKernel (Space n) v w =
      ∫ ω : sphere (0:Space n) 1, ∫ η : sphere (0:Space n) 1, ‖r • ω.1-s • η.1‖
      ∂sphereLaw (Space n) ∂sphereLaw (Space n) := by
    unfold angularVolumeKernel
    rw [finrank_space]
    simp only [Nat.cast_add,Nat.cast_one,r,s,radius]
  have hActual := ShellAngleKernel.sphere_pair_mean_factor (Space n) hr hs
  dsimp only at hActual
  rw [ShellAngleKernel.dotLaw_space_eq_angleLaw n,hRatio] at hActual
  have hc : contrast a b = (sechArg (b-a))^2 := by
    rw [contrast_eq_exp_ratio_sq]
    rw [ratio_exp_eq_inv_cosh]
    unfold sechArg
    congr 3
    ring
  have hcubic : cubicFactor t (contrast a b) = cubic d (sechArg (b-a)) := by
    rw [hc]
    exact cubicFactor_recip_eq hd
  change angularVolumeKernel (Space n) v w/(Real.sqrt 2*R) = quadraticKernel t a b+fullMeanResidual n a b
  rw [hAngular,hActual]
  calc
    _ = (Real.sqrt (r^2+s^2)/(Real.sqrt 2*R)) *
        (∫ c, Real.sqrt (1-sechArg (b-a)*c) ∂ActualSphereAngle.angleLaw n) := by ring
    _ = _ := by
      rw [hF]
      unfold fullMeanResidual kernelResidual cubicKernel angularCorrection angularError
      rw [hcubic]
      ring

#print axioms shell_actual_kernel_normalized_residual
end VarianceRadialError

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanWindow ShellMeanQuadraticIntegral ShellMeanRadialDerivative
namespace VarianceRadialError

abbrev unitWindow : Measure ℝ := window 0

theorem unitWindow_integral_shift (u : ℝ) (f : ℝ → ℝ) :
    (∫ w, f (u+w) ∂unitWindow) = ∫ v in u..u+1, f v := by
  change (∫ w in Ioc (0:ℝ) (0+1), f (u+w)) = _
  rw [zero_add, ← intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  calc
    _ = ∫ w in (0:ℝ)..1, f (w+u) := by
      apply intervalIntegral.integral_congr
      intro w _
      change f (u+w) = f (w+u)
      rw [add_comm u w]
    _ = _ := by simpa only [zero_add,add_comm (1:ℝ) u] using
      (intervalIntegral.integral_comp_add_right f (a := 0) (b := 1) u)

theorem unitWindow_shiftedLog_moment (u : ℝ) (k : ℕ) :
    (∫ w, shiftedLog u w^k ∂unitWindow) = ∫ v in u..u+1, relativeLog u v^k :=
  unitWindow_integral_shift u (fun v => relativeLog u v^k)

theorem unitWindow_shiftedLog_integrable {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Integrable (fun w => shiftedLog u w^k) unitWindow := by
  have hm : Measurable (fun w => shiftedLog u w^k) := by unfold shiftedLog relativeLog; fun_prop
  apply (integrable_const ((1/u)^k)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
  have hbox := shiftedLog_box hu (le_refl u) (w := w) ⟨hw.1.le,by simpa using hw.2⟩
  rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg hbox.1]
  exact pow_le_pow_left₀ hbox.1 hbox.2 k

theorem unitWindow_prod_mem :
    ∀ᵐ p : ℝ×ℝ ∂unitWindow.prod unitWindow, p ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1 := by
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with v hv
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
  exact ⟨by simpa using hv,by simpa using hw⟩

def normalizedMeanResidual (n : ℕ) (u : ℝ) : ℝ :=
  let t : ℝ := 1/((n:ℝ)+1)
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v^2
  let μ := volumeShellMeasure (Space n) u (u+1)
  innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1)) -
    (1-t*(J1+1/8)+t^2*(3*J2/4-J1^2/4+J1/8-15/128))

def normalizedSecondResidual (n : ℕ) (u : ℝ) : ℝ :=
  let t : ℝ := 1/((n:ℝ)+1)
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v^2
  let μ := volumeShellMeasure (Space n) u (u+1)
  (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) -
    (1-2*t*J1+2*t^2*J2)

def shiftedActualKernel (n : ℕ) (u : ℝ) (p : ℝ×ℝ) : ℝ :=
  angularVolumeKernel (Space n) (u+p.1) (u+p.2)/(Real.sqrt 2*radius n (u+1))

theorem shiftedActualKernel_integrable (n : ℕ) (u : ℝ) :
    Integrable (shiftedActualKernel n u) (unitWindow.prod unitWindow) := by
  have hShift : Continuous (fun p : ℝ×ℝ => (u+p.1,u+p.2)) := by fun_prop
  have hCont := (continuous_angularVolumeKernel n).comp hShift
  have hc : Continuous (shiftedActualKernel n u) := by
    unfold shiftedActualKernel
    exact hCont.div_const (Real.sqrt 2*radius n (u+1))
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0,0),⟨⟨le_rfl,by norm_num⟩,⟨le_rfl,by norm_num⟩⟩⟩
  obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn hKne hc.abs.continuousOn
  have hm : AEStronglyMeasurable (shiftedActualKernel n u) (unitWindow.prod unitWindow) := hc.measurable.aestronglyMeasurable
  have hi : Integrable (fun _ : ℝ×ℝ => |shiftedActualKernel n u q|) (unitWindow.prod unitWindow) := integrable_const _
  refine hi.mono' hm ?_
  filter_upwards [unitWindow_prod_mem] with p hp
  rw [Real.norm_eq_abs]
  exact hmax (show p ∈ K from ⟨⟨hp.1.1.le,hp.1.2⟩,⟨hp.2.1.le,hp.2.2⟩⟩)

theorem normalizedActualMean_eq_unitWindow {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    let μ := volumeShellMeasure (Space n) u (u+1)
    innerSpaceMean μ μ/(Real.sqrt 2*radius n (u+1)) =
      ∫ p, shiftedActualKernel n u p ∂unitWindow.prod unitWindow := by
  dsimp only
  rw [shell_pair_mean_volume_coordinates (Space n) hu,integral_prod _ (shiftedActualKernel_integrable n u)]
  unfold shiftedActualKernel
  -- Both shifted volume coordinates range over the fixed unit interval.
  have hi (v : ℝ) :
      (∫ w, angularVolumeKernel (Space n) (u+v) (u+w)/(Real.sqrt 2*radius n (u+1)) ∂unitWindow) =
        ∫ w in u..u+1, angularVolumeKernel (Space n) (u+v) w/(Real.sqrt 2*radius n (u+1)) :=
    unitWindow_integral_shift u (fun w => angularVolumeKernel (Space n) (u+v) w/(Real.sqrt 2*radius n (u+1)))
  simp_rw [hi]
  rw [unitWindow_integral_shift u (fun v => ∫ w in u..u+1,
    angularVolumeKernel (Space n) v w/(Real.sqrt 2*radius n (u+1)))]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro v _
  exact (intervalIntegral.integral_div (Real.sqrt 2*radius n (u+1)) (fun w => angularVolumeKernel (Space n) v w)).symm

def fixedMeanResidual (n : ℕ) (u : ℝ) (p : ℝ×ℝ) : ℝ :=
  let t : ℝ := 1/((n:ℝ)+1)
  fullMeanResidual n (t*shiftedLog u p.1) (t*shiftedLog u p.2)

theorem normalizedMeanResidual_eq_integral {n : ℕ} {u : ℝ} (hu : 0 < u) :
    Integrable (fixedMeanResidual n u) (unitWindow.prod unitWindow) ∧
      normalizedMeanResidual n u = ∫ p, fixedMeanResidual n u p ∂unitWindow.prod unitWindow := by
  let t : ℝ := 1/((n:ℝ)+1)
  let L := shiftedLog u
  let Q (p : ℝ×ℝ) := quadraticKernel t (t*L p.1) (t*L p.2)
  have hI1 : Integrable L unitWindow := by
    simpa [L] using unitWindow_shiftedLog_integrable hu 1
  have hI2 : Integrable (fun w => L w^2) unitWindow := unitWindow_shiftedLog_integrable hu 2
  have hQ := quadratic_integrable_integral unitWindow L hI1 hI2 t
  dsimp only at hQ
  have hQint : Integrable Q (unitWindow.prod unitWindow) := hQ.1
  have hQval := hQ.2
  change (∫ p, Q p ∂unitWindow.prod unitWindow) = _ at hQval
  have hMoment1 : ∫ w, L w ∂unitWindow = ∫ v in u..u+1, relativeLog u v := by
    simpa [L] using unitWindow_shiftedLog_moment u 1
  have hMoment2 : ∫ w, L w^2 ∂unitWindow = ∫ v in u..u+1, relativeLog u v^2 :=
    unitWindow_shiftedLog_moment u 2
  rw [hMoment1,hMoment2] at hQval
  have hGeom := shiftedActualKernel_integrable n u
  have he : (fun p => shiftedActualKernel n u p-Q p) =ᵐ[unitWindow.prod unitWindow] fixedMeanResidual n u := by
    filter_upwards [unitWindow_prod_mem] with p hp
    have h1 : 0 < u+p.1 := by linarith [hp.1.1]
    have h2 : 0 < u+p.2 := by linarith [hp.2.1]
    have h := shell_actual_kernel_normalized_residual (n := n) hu.le h1 h2
    dsimp only at h
    change shiftedActualKernel n u p=Q p+fixedMeanResidual n u p at h
    linarith only [h]
  refine ⟨(hGeom.sub hQint).congr he,?_⟩
  unfold normalizedMeanResidual
  dsimp only
  rw [normalizedActualMean_eq_unitWindow (n := n) hu.le,← hQval,← integral_sub hGeom hQint]
  exact integral_congr_ae he

theorem normalizedMeanResidual_lipschitz {n : ℕ} (hn : 2 ≤ n)
    {ε u v : ℝ} (hε : 0 < ε) (hu : ε ≤ u) (hv : ε ≤ v)
    (hSmall : (1/((n:ℝ)+1))*(1/ε) ≤ 1/4) :
    let t : ℝ := 1/((n:ℝ)+1)
    let B := 1/ε
    |normalizedMeanResidual n u-normalizedMeanResidual n v| ≤
      ((12*(4*B^2+2*B+1)+300)*4*B)*t^3*|u-v| := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let B := 1/ε
  obtain ⟨hiu,heu⟩ := normalizedMeanResidual_eq_integral (n := n) (hε.trans_le hu)
  obtain ⟨hiv,hev⟩ := normalizedMeanResidual_eq_integral (n := n) (hε.trans_le hv)
  erw [heu,hev,← integral_sub hiu hiv]
  have hPt : ∀ᵐ p ∂unitWindow.prod unitWindow,
      ‖fixedMeanResidual n u p-fixedMeanResidual n v p‖ ≤
        ((12*(4*B^2+2*B+1)+300)*4*B)*t^3*|u-v| := by
    filter_upwards [unitWindow_prod_mem] with p hp
    have h1 : p.1 ∈ Icc (0:ℝ) 1 := ⟨hp.1.1.le,hp.1.2⟩
    have h2 : p.2 ∈ Icc (0:ℝ) 1 := ⟨hp.2.1.le,hp.2.2⟩
    have hL := shiftedLog_box hε hu h1
    have hL' := shiftedLog_box hε hv h1
    have hM := shiftedLog_box hε hu h2
    have hM' := shiftedLog_box hε hv h2
    have h := fullMeanResidual_lipschitz_scaled hn hSmall hL hL' hM hM'
    dsimp only at h
    change |fixedMeanResidual n u p-fixedMeanResidual n v p| ≤ _ at h
    have ha := shiftedLog_lipschitz hε hu hv h1
    have hb := shiftedLog_lipschitz hε hu hv h2
    have hB : 0 < B := by dsimp [B]; positivity
    have ht : 0 ≤ t := by dsimp [t]; positivity
    rw [Real.norm_eq_abs]
    refine h.trans ?_
    have hc : 0 ≤ (12*(4*B^2+2*B+1)+300)*t^3 := by positivity
    have hsum : |shiftedLog u p.1-shiftedLog v p.1|+
        |shiftedLog u p.2-shiftedLog v p.2| ≤ 4*B*|u-v| := by
      calc
        _ ≤ 2/ε*|u-v|+2/ε*|u-v| := add_le_add ha hb
        _ = _ := by dsimp [B]; ring
    have hh := mul_le_mul_of_nonneg_left hsum hc
    change _ ≤ _
    linarith only [hh]
  have h := norm_integral_le_of_norm_le_const hPt
  change |∫ p, fixedMeanResidual n u p-fixedMeanResidual n v p ∂unitWindow.prod unitWindow| ≤
    ((12*(4*B^2+2*B+1)+300)*4*B)*t^3*|u-v|
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

#print axioms unitWindow_shiftedLog_moment
#print axioms shiftedActualKernel_integrable
#print axioms normalizedMeanResidual_eq_integral
#print axioms normalizedMeanResidual_lipschitz

end VarianceRadialError

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanWindow ShellMeanRadialDerivative
namespace VarianceRadialError

def fixedSecondResidual (n : ℕ) (u w : ℝ) : ℝ :=
  secondMomentResidual ((1/((n:ℝ)+1))*shiftedLog u w)

theorem normalizedSecondMoment_eq_unitWindow {n : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    let μ := volumeShellMeasure (Space n) u (u+1)
    let t : ℝ := 1/((n:ℝ)+1)
    (∫ p : Space n×Space n, ‖p.1-p.2‖^2 ∂μ.prod μ)/(2*(radius n (u+1))^2) =
      ∫ w, Real.exp (-(2*(t*shiftedLog u w))) ∂unitWindow := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let t := 1/d
  have hd : 0 < d := by dsimp [d]; positivity
  have hU : 0 < u+1 := by linarith
  have hR : (radius n (u+1))^2 = (u+1)^(2/d) := by
    change ((u+1)^d⁻¹)^2=_
    rw [← Real.rpow_mul_natCast hU.le]
    congr 1
    push_cast
    ring
  have h := relativeLog_exp_integral_eq_rpow hu (show 0≤2/d by positivity)
  have hExp : (fun w => Real.exp (-(2*(t*shiftedLog u w)))) =
      fun w => Real.exp (-(2/d)*relativeLog u (u+w)) := by
    funext w; unfold shiftedLog; congr 1; dsimp [t]; ring
  change _ = ∫ w, Real.exp (-(2*(t*shiftedLog u w))) ∂unitWindow
  rw [hExp,unitWindow_integral_shift u (fun v=>Real.exp (-(2/d)*relativeLog u v)),h,shell_pair_second_moment (n := n) hu,hR]
  change 2*((((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d)))/(2*(u+1)^(2/d)) =
      (((u+1)^(1+2/d)-u^(1+2/d))/(1+2/d))/(u+1)^(2/d)
  field_simp [show (u+1)^(2/d)≠0 from (Real.rpow_pos_of_pos hU _).ne']

theorem normalizedSecondResidual_eq_integral {n : ℕ} {u : ℝ} (hu : 0 < u) :
    Integrable (fixedSecondResidual n u) unitWindow ∧
      normalizedSecondResidual n u = ∫ w, fixedSecondResidual n u w ∂unitWindow := by
  let t : ℝ := 1/((n:ℝ)+1)
  let L := shiftedLog u
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hI1 : Integrable L unitWindow := by simpa [L] using unitWindow_shiftedLog_integrable hu 1
  have hI2 : Integrable (fun w => L w^2) unitWindow := unitWindow_shiftedLog_integrable hu 2
  let P (w : ℝ) := 1-2*t*L w+2*t^2*L w^2
  let E (w : ℝ) := Real.exp (-(2*(t*L w)))
  have hP : Integrable P unitWindow :=
    ((integrable_const _).sub (hI1.const_mul _)).add (hI2.const_mul _)
  have hPval : (∫ w, P w ∂unitWindow) =
      1-2*t*(∫ v in u..u+1, relativeLog u v)+2*t^2*(∫ v in u..u+1,relativeLog u v^2) := by
    unfold P
    erw [integral_add ((integrable_const _).sub (hI1.const_mul _)) (hI2.const_mul _),
      integral_sub (integrable_const _) (hI1.const_mul _),
      integral_const,integral_const_mul,integral_const_mul]
    have hM1 : ∫ w, L w ∂unitWindow = ∫ v in u..u+1, relativeLog u v := by
      simpa [L] using unitWindow_shiftedLog_moment u 1
    have hM2 : ∫ w, L w^2 ∂unitWindow = ∫ v in u..u+1, relativeLog u v^2 :=
      unitWindow_shiftedLog_moment u 2
    rw [hM1,hM2]
    simp [Measure.real]
  have hEmeas : Measurable E := by unfold E L shiftedLog relativeLog; fun_prop
  have hEI : Integrable E unitWindow := by
    apply (integrable_const (1:ℝ)).mono' hEmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have hL := shiftedLog_box hu (le_refl u) (show w∈Icc 0 1 from ⟨hw.1.le,by simpa using hw.2⟩)
    unfold E
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have hL0 : 0 ≤ L w := hL.1
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he : fixedSecondResidual n u = fun w => E w-P w := by
    funext w
    unfold fixedSecondResidual secondMomentResidual E P
    ring
  refine ⟨?_,?_⟩
  · rw [he]
    exact hEI.sub hP
  · unfold normalizedSecondResidual
    dsimp only
    rw [normalizedSecondMoment_eq_unitWindow (n := n) hu.le,← hPval,← integral_sub hEI hP,he]

theorem normalizedSecondResidual_lipschitz {n : ℕ} {ε u v : ℝ}
    (hε : 0 < ε) (hu : ε ≤ u) (hv : ε ≤ v) :
    let t : ℝ := 1/((n:ℝ)+1)
    let B := 1/ε
    |normalizedSecondResidual n u-normalizedSecondResidual n v| ≤ 8*B^3*t^3*|u-v| := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let B := 1/ε
  obtain ⟨hiu,heu⟩ := normalizedSecondResidual_eq_integral (n := n) (hε.trans_le hu)
  obtain ⟨hiv,hev⟩ := normalizedSecondResidual_eq_integral (n := n) (hε.trans_le hv)
  rw [heu,hev,← integral_sub hiu hiv]
  have hPt : ∀ᵐ w ∂unitWindow, ‖fixedSecondResidual n u w-fixedSecondResidual n v w‖ ≤
      8*B^3*t^3*|u-v| := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have h : w ∈ Icc (0:ℝ) 1 := ⟨hw.1.le,by simpa using hw.2⟩
    have hL := shiftedLog_box hε hu h
    have hM := shiftedLog_box hε hv h
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hb := secondMomentResidual_lipschitz_scaled ht hL hM
    have hLips := shiftedLog_lipschitz hε hu hv h
    rw [Real.norm_eq_abs]
    refine hb.trans ?_
    have hh := mul_le_mul_of_nonneg_left hLips (show 0≤4*B^2*t^3 by positivity)
    calc
      _ ≤ 4*B^2*t^3*(2/ε*|u-v|) := hh
      _ = _ := by dsimp [B]; ring
  have h := norm_integral_le_of_norm_le_const hPt
  change |∫ w, fixedSecondResidual n u w-fixedSecondResidual n v w ∂unitWindow| ≤ 8*B^3*t^3*|u-v|
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h

theorem relativeLog_first_lipschitz {ε u v : ℝ}
    (hε : 0 < ε) (hu : ε ≤ u) (hv : ε ≤ v) :
    |(∫ w in u..u+1, relativeLog u w)-(∫ w in v..v+1, relativeLog v w)| ≤ (2/ε)*|u-v| := by
  have hiu : Integrable (fun w => shiftedLog u w) unitWindow := by
    simpa using unitWindow_shiftedLog_integrable (hε.trans_le hu) 1
  have hiv : Integrable (fun w => shiftedLog v w) unitWindow := by
    simpa using unitWindow_shiftedLog_integrable (hε.trans_le hv) 1
  rw [← unitWindow_integral_shift u (relativeLog u),← unitWindow_integral_shift v (relativeLog v)]
  change |(∫ w, shiftedLog u w ∂unitWindow)-(∫ w, shiftedLog v w ∂unitWindow)|≤_
  rw [← integral_sub hiu hiv]
  have hp : ∀ᵐ w ∂unitWindow, ‖shiftedLog u w-shiftedLog v w‖ ≤ (2/ε)*|u-v| := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    rw [Real.norm_eq_abs]
    exact shiftedLog_lipschitz hε hu hv ⟨hw.1.le,by simpa using hw.2⟩
  simpa [Real.norm_eq_abs,Measure.real] using norm_integral_le_of_norm_le_const hp

theorem relativeLog_second_lipschitz {ε u v : ℝ}
    (hε : 0 < ε) (hu : ε ≤ u) (hv : ε ≤ v) :
    |(∫ w in u..u+1, relativeLog u w^2)-(∫ w in v..v+1, relativeLog v w^2)| ≤ 4*(1/ε)^2*|u-v| := by
  have hiu := unitWindow_shiftedLog_integrable (hε.trans_le hu) 2
  have hiv := unitWindow_shiftedLog_integrable (hε.trans_le hv) 2
  rw [← unitWindow_shiftedLog_moment u 2,← unitWindow_shiftedLog_moment v 2,← integral_sub hiu hiv]
  have hp : ∀ᵐ w ∂unitWindow,
      ‖shiftedLog u w^2-shiftedLog v w^2‖ ≤ 4*(1/ε)^2*|u-v| := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have h : w∈Icc (0:ℝ) 1 := ⟨hw.1.le,by simpa using hw.2⟩
    have huB := shiftedLog_box hε hu h
    have hvB := shiftedLog_box hε hv h
    have hLip := shiftedLog_lipschitz hε hu hv h
    rw [Real.norm_eq_abs,show shiftedLog u w^2-shiftedLog v w^2=
      (shiftedLog u w-shiftedLog v w)*(shiftedLog u w+shiftedLog v w) by ring,abs_mul,
      abs_of_nonneg (add_nonneg huB.1 hvB.1)]
    have hSum : shiftedLog u w+shiftedLog v w ≤ 2/ε := by
      calc
        _ ≤ 1/ε+1/ε := add_le_add huB.2 hvB.2
        _ = _ := by ring
    have hh := mul_le_mul hLip hSum (add_nonneg huB.1 hvB.1) (by positivity : 0≤(2/ε)*|u-v|)
    calc
      _ ≤ (2/ε*|u-v|)*(2/ε) := hh
      _ = _ := by ring
  simpa [Real.norm_eq_abs,Measure.real] using norm_integral_le_of_norm_le_const hp

#print axioms normalizedSecondMoment_eq_unitWindow
#print axioms normalizedSecondResidual_eq_integral
#print axioms normalizedSecondResidual_lipschitz
#print axioms relativeLog_first_lipschitz
#print axioms relativeLog_second_lipschitz
end VarianceRadialError
