/- SPDX-License-Identifier: MIT -/
import ShellShiftPerturbation
import ShellMeanThirdTaylor
import ShellActualResidualLipschitz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option warningAsError true
noncomputable section
namespace ShellShiftPerturbation

/-- Explicit closed third coefficient in the logarithmic shell coordinate.
Its identification with the geometric coefficient follows from the closed
logarithmic moments, independently of the derivative remainder estimate. -/
def shiftVolume (z : ℝ) : ℝ := (Real.exp (2*z)-1)⁻¹
def shiftQ (z : ℝ) : ℝ := 2*z*shiftVolume z
def shiftJ1 (z : ℝ) : ℝ := 1-shiftQ z
def shiftJ2 (z : ℝ) : ℝ := 2-2*shiftQ z-2*z*shiftQ z
def shiftJ3 (z : ℝ) : ℝ := 3*shiftJ2 z-4*z^2*shiftQ z
def shiftL (z : ℝ) : ℝ := Real.log (1+shiftVolume z)
def shiftC2 (z : ℝ) : ℝ := shiftJ2 z-(shiftJ1 z)^2-shiftJ1 z+7/16
def shiftC3 (z : ℝ) : ℝ :=
  -(shiftJ1 z)^3+5*(shiftJ1 z)^2/4+5*shiftJ1 z*shiftJ2 z/2-
    7*shiftJ1 z/8-shiftJ2 z/4-3*shiftJ3 z/2+15/64
def shiftB (z : ℝ) : ℝ :=
  shiftC3 z+2*shiftL z*shiftC2 z+(shiftL z)^2

private theorem shiftVolume_pos {z : ℝ} (hz : 0<z) : 0<shiftVolume z := by
  unfold shiftVolume
  exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

private theorem shiftVolume_deriv {z : ℝ} (hz : 0<z) :
    HasDerivAt shiftVolume (-2*shiftVolume z*(1+shiftVolume z)) z := by
  have he : 1<Real.exp (2*z) := Real.one_lt_exp_iff.mpr (by linarith)
  have hf : HasDerivAt (fun z : ℝ => Real.exp (2*z)) (2*Real.exp (2*z)) z := by
    have h := (Real.hasDerivAt_exp (2*z)).comp z ((hasDerivAt_id z).const_mul 2)
    change HasDerivAt (fun z : ℝ => Real.exp (2*z)) _ z at h
    apply h.congr_deriv
    change Real.exp (2*z)*(2*1)=_
    ring
  have hg := (hf.sub_const 1).inv (sub_ne_zero.mpr he.ne')
  change HasDerivAt shiftVolume _ z at hg
  apply hg.congr_deriv
  unfold shiftVolume
  field_simp [sub_ne_zero.mpr he.ne']
  ring

private def shiftDQ (z : ℝ) := 2*shiftVolume z-4*z*shiftVolume z*(1+shiftVolume z)
private def shiftDJ1 (z : ℝ) := -shiftDQ z
private def shiftDJ2 (z : ℝ) := -2*shiftDQ z-2*shiftQ z-2*z*shiftDQ z
private def shiftDJ3 (z : ℝ) := 3*shiftDJ2 z-8*z*shiftQ z-4*z^2*shiftDQ z
private def shiftDL (z : ℝ) := -2*shiftVolume z
private def shiftDC2 (z : ℝ) := shiftDJ2 z-2*shiftJ1 z*shiftDJ1 z-shiftDJ1 z
private def shiftDC3 (z : ℝ) :=
  (-3*(shiftJ1 z)^2+5*shiftJ1 z/2+5*shiftJ2 z/2-7/8)*shiftDJ1 z+
    (5*shiftJ1 z/2-1/4)*shiftDJ2 z-(3/2)*shiftDJ3 z

private theorem shiftQ_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftQ (shiftDQ z) z := by
  have h := ((hasDerivAt_id z).const_mul 2).mul (shiftVolume_deriv hz)
  change HasDerivAt shiftQ _ z at h
  apply h.congr_deriv
  unfold shiftDQ
  change 2*1*shiftVolume z+2*z*(-2*shiftVolume z*(1+shiftVolume z))=_
  ring

private theorem shiftJ1_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftJ1 (shiftDJ1 z) z := by
  exact (shiftQ_deriv hz).const_sub 1

private theorem shiftJ2_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftJ2 (shiftDJ2 z) z := by
  have h := (((shiftQ_deriv hz).const_mul 2).const_sub 2).sub
    (((hasDerivAt_id z).const_mul 2).mul (shiftQ_deriv hz))
  change HasDerivAt shiftJ2 _ z at h
  apply h.congr_deriv
  unfold shiftDJ2
  change -(2*shiftDQ z)-(2*1*shiftQ z+2*z*shiftDQ z)=_
  ring

private theorem shiftJ3_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftJ3 (shiftDJ3 z) z := by
  have h := ((shiftJ2_deriv hz).const_mul 3).sub
    ((((hasDerivAt_id z).pow 2).const_mul 4).mul (shiftQ_deriv hz))
  change HasDerivAt shiftJ3 _ z at h
  apply h.congr_deriv
  unfold shiftDJ3
  change 3*shiftDJ2 z-(4*(2*z^1*1)*shiftQ z+4*z^2*shiftDQ z)=_
  ring

private theorem shiftL_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftL (shiftDL z) z := by
  have hv := shiftVolume_pos hz
  have h := ((shiftVolume_deriv hz).const_add 1).log (show 1+shiftVolume z≠0 by positivity)
  change HasDerivAt shiftL _ z at h
  apply h.congr_deriv
  unfold shiftDL
  field_simp [show 1+shiftVolume z≠0 by positivity]

private theorem shiftC2_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftC2 (shiftDC2 z) z := by
  have h := (((shiftJ2_deriv hz).sub ((shiftJ1_deriv hz).pow 2)).sub (shiftJ1_deriv hz)).add_const (7/16)
  change HasDerivAt shiftC2 _ z at h
  apply h.congr_deriv
  unfold shiftDC2
  change shiftDJ2 z-2*(shiftJ1 z)^1*shiftDJ1 z-shiftDJ1 z=_
  ring

private theorem shiftC3_deriv {z : ℝ} (hz : 0<z) : HasDerivAt shiftC3 (shiftDC3 z) z := by
  have hj := shiftJ1_deriv hz
  have hk := shiftJ2_deriv hz
  have hm := shiftJ3_deriv hz
  have h := (((((((hj.pow 3).neg).add (((hj.pow 2).const_mul 5).div_const 4)).add
    (((hj.mul hk).const_mul 5).div_const 2)).sub ((hj.const_mul 7).div_const 8)).sub
      (hk.div_const 4)).sub (hm.const_mul (3/2))).add_const (15/64)
  -- Function-level Pi algebra needs explicit pointwise congruence.
  convert h using 1
  case e'_4 => rfl
  case e'_5 => rfl
  case e'_8 =>
    funext w
    simp only [shiftC3,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply]
    ring
  case e'_9 =>
    unfold shiftDC3
    simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    ring

/-- Derivative of the explicit closed third coefficient for every z>0. -/
theorem shiftB_hasDerivAt {z : ℝ} (hz : 0<z) :
    HasDerivAt shiftB (shiftDC3 z+2*shiftDL z*shiftC2 z+
      2*shiftL z*shiftDC2 z+2*shiftL z*shiftDL z) z := by
  have h := ((shiftC3_deriv hz).add (((shiftL_deriv hz).const_mul 2).mul (shiftC2_deriv hz))).add
    ((shiftL_deriv hz).pow 2)
  change HasDerivAt shiftB _ z at h
  apply h.congr_deriv
  change shiftDC3 z+(2*shiftDL z*shiftC2 z+2*shiftL z*shiftDC2 z)+2*(shiftL z)^1*shiftDL z=_
  ring

/-- Explicit slope of the third coefficient at the stationary logarithmic
shell root, expressed using the equivalent volume-parameter equation. -/
theorem shiftB_hasDerivAt_stationary {r : ℝ} (hr : 0<r)
    (hroot : r*(1+2*shiftVolume r)=3/2) :
    HasDerivAt shiftB ((3/2-r)*(r^2+3*r/2-43/8-129/(16*r))) r := by
  let q := 3/2-r
  have hv : shiftVolume r=q/(2*r) := by
    apply (eq_div_iff (by positivity : 2*r≠0)).mpr
    dsimp [q]
    linarith only [hroot]
  have hq : shiftQ r=q := by unfold shiftQ; rw [hv]; field_simp [hr.ne']
  have hJ1 : shiftJ1 r=r-1/2 := by unfold shiftJ1; rw [hq]; dsimp [q]; ring
  have hJ2 : shiftJ2 r=2*r^2-r-1 := by unfold shiftJ2; rw [hq]; dsimp [q]; ring
  have hDQ : shiftDQ r= -q*(1+1/(2*r)) := by
    unfold shiftDQ
    rw [hv]
    dsimp [q]
    field_simp [hr.ne']
    ring
  have hdj : shiftDJ1 r=q*(1+1/(2*r)) := by unfold shiftDJ1; rw [hDQ]; ring
  have hdk : shiftDJ2 r=q*(2*r+1+1/r) := by
    unfold shiftDJ2
    rw [hDQ,hq]
    field_simp [hr.ne']
    ring
  have hdm : shiftDJ3 r=q*(4*r^2+3+3/r) := by
    unfold shiftDJ3
    rw [hdk,hDQ,hq]
    field_simp [hr.ne']
    ring
  have hdL : shiftDL r= -q/r := by unfold shiftDL; rw [hv]; ring
  have H := shiftB_hasDerivAt hr
  unfold shiftDC3 shiftDC2 shiftC2 at H
  rw [hJ1,hJ2,hdj,hdk,hdm,hdL] at H
  apply H.congr_deriv
  exact root_third_coefficient_slope_identity r q (shiftL r) hr.ne'

#print axioms shiftVolume_deriv
#print axioms shiftB_hasDerivAt
#print axioms shiftB_hasDerivAt_stationary

end ShellShiftPerturbation

noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight
open ShellMeanRadialDerivative ShellMeanWindow ShellMeanThird
namespace VarianceRadialError

def cubicSecondResidual (a : ℝ) :=
  secondMomentResidual a+(4/3)*a^3

theorem cubicSecondResidual_hasDerivAt (a : ℝ) :
    HasDerivAt cubicSecondResidual (-2*(Real.exp (-(2*a))-(1-2*a+2*a^2))) a := by
  have h := (secondMomentResidual_hasDerivAt a).add (((hasDerivAt_id a).pow 3).const_mul (4/3))
  change HasDerivAt cubicSecondResidual _ a at h
  apply h.congr_deriv
  change -2*(Real.exp (-(2*a))-(1-2*a))+(4/3)*(3*a^2*1)=_
  ring

theorem cubicSecondResidual_derivative_bound {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/2) :
    |deriv cubicSecondResidual a| ≤ 64*a^3 := by
  rw [(cubicSecondResidual_hasDerivAt a).deriv,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0)]
  have he := exp_cubic_error (show |-(2*a)| ≤ 1 by rw [abs_neg,abs_of_nonneg (by positivity)]; linarith)
  have hh := abs_add_le (Real.exp (-(2*a))-(1+(-(2*a))+ (-(2*a))^2/2+ (-(2*a))^3/6)) ((-(2*a))^3/6)
  rw [show Real.exp (-(2*a))-(1+(-(2*a))+ (-(2*a))^2/2+ (-(2*a))^3/6)+(-(2*a))^3/6=
    Real.exp (-(2*a))-(1-2*a+2*a^2) by ring] at hh
  rw [show (-(2*a))^3/6=-(4/3)*a^3 by ring,abs_mul,abs_of_nonpos (by norm_num : (-(4/3):ℝ) ≤ 0),
    abs_of_nonneg (pow_nonneg ha 3)] at hh
  rw [show (-(2*a))^3/6=-(4/3)*a^3 by ring] at he
  have h4 : 2*a^4 ≤ a^3 := by nlinarith only [mul_nonneg (pow_nonneg ha 3) (show 0 ≤ 1-2*a by linarith)]
  nlinarith only [he,hh,h4,pow_nonneg ha 3]

theorem cubicSecondResidual_lipschitz_scaled {t B L M : ℝ}
    (ht : 0 ≤ t) (htB : t*B ≤ 1/2) (hL : L∈Icc 0 B) (hM : M∈Icc 0 B) :
    |cubicSecondResidual (t*L)-cubicSecondResidual (t*M)| ≤ 64*B^3*t^4*|L-M| := by
  have hB : 0 ≤ B := hL.1.trans hL.2
  let I := Icc (0:ℝ) (t*B)
  have hdiff (x : ℝ) (_ : x∈I) : DifferentiableAt ℝ cubicSecondResidual x :=
    (cubicSecondResidual_hasDerivAt x).differentiableAt
  have hbound (x : ℝ) (hx : x∈I) : ‖deriv cubicSecondResidual x‖ ≤ 64*(t*B)^3 := by
    rw [Real.norm_eq_abs]
    exact (cubicSecondResidual_derivative_bound hx.1 (hx.2.trans htB)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 3) (by norm_num))
  have ha (x : ℝ) (hx : x∈Icc 0 B) : t*x∈I := ⟨mul_nonneg ht hx.1,mul_le_mul_of_nonneg_left hx.2 ht⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) (ha M hM) (ha L hL)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg ht] at h
  linarith only [h]

/-- Actual normalized squared-distance third-order remainder. -/
def normalizedSecondThirdResidual (n : ℕ) (u : ℝ) :=
  normalizedSecondResidual n u+(4/3)*(1/((n:ℝ)+1))^3*(∫ v in u..u+1,relativeLog u v^3)

def fixedSecondThirdResidual (n : ℕ) (u w : ℝ) :=
  cubicSecondResidual ((1/((n:ℝ)+1))*shiftedLog u w)

theorem normalizedSecondThirdResidual_eq_integral {n : ℕ} {u : ℝ} (hu : 0<u) :
    Integrable (fixedSecondThirdResidual n u) unitWindow ∧
      normalizedSecondThirdResidual n u=∫ w,fixedSecondThirdResidual n u w ∂unitWindow := by
  let t : ℝ := 1/((n:ℝ)+1)
  obtain ⟨hi,he⟩ := normalizedSecondResidual_eq_integral (n := n) hu
  have h3 := (unitWindow_shiftedLog_integrable hu 3).const_mul ((4/3)*t^3)
  have hEq : fixedSecondThirdResidual n u = fun w =>
      fixedSecondResidual n u w+((4/3)*t^3)*shiftedLog u w^3 := by
    funext w
    unfold fixedSecondThirdResidual cubicSecondResidual fixedSecondResidual
    dsimp [t]
    ring
  refine ⟨?_,?_⟩
  · rw [hEq]; exact hi.add h3
  · unfold normalizedSecondThirdResidual
    rw [he,hEq,integral_add hi h3,integral_const_mul,
      unitWindow_shiftedLog_moment u 3]

/-- The actual normalized squared-distance third-order remainder varies
by O(d⁻⁴)|u-v| on each positive-lower-bounded shell-parameter family.
This is one of the two moment inputs needed for the eventual optimizer shift. -/
theorem normalizedSecondThirdResidual_lipschitz {n : ℕ} {ε u v : ℝ}
    (hε : 0<ε) (hu : ε ≤ u) (hv : ε ≤ v)
    (hsmall : (1/((n:ℝ)+1))*(1/ε) ≤ 1/2) :
    let t : ℝ := 1/((n:ℝ)+1)
    let B := 1/ε
    |normalizedSecondThirdResidual n u-normalizedSecondThirdResidual n v| ≤ 
      128*B^4*t^4*|u-v| := by
  dsimp only
  let t : ℝ := 1/((n:ℝ)+1)
  let B := 1/ε
  obtain ⟨hiu,heu⟩ := normalizedSecondThirdResidual_eq_integral (n := n) (hε.trans_le hu)
  obtain ⟨hiv,hev⟩ := normalizedSecondThirdResidual_eq_integral (n := n) (hε.trans_le hv)
  rw [heu,hev,← integral_sub hiu hiv]
  have hPt : ∀ᵐ w ∂unitWindow, ‖fixedSecondThirdResidual n u w-fixedSecondThirdResidual n v w‖ ≤ 
      128*B^4*t^4*|u-v| := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0:ℝ) (0+1)) measurableSet_Ioc] with w hw
    have h : w∈Icc (0:ℝ) 1 := ⟨hw.1.le,by simpa using hw.2⟩
    have hL := shiftedLog_box hε hu h
    have hM := shiftedLog_box hε hv h
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hb := cubicSecondResidual_lipschitz_scaled ht hsmall hL hM
    have hLips := shiftedLog_lipschitz hε hu hv h
    rw [Real.norm_eq_abs]
    refine hb.trans ?_
    have hh := mul_le_mul_of_nonneg_left hLips (show 0 ≤ 64*B^3*t^4 by positivity)
    calc
      _  ≤  64*B^3*t^4*(2/ε*|u-v|) := hh
      _ = _ := by dsimp [B]; ring
  have h := norm_integral_le_of_norm_le_const hPt
  change |∫ w, fixedSecondThirdResidual n u w-fixedSecondThirdResidual n v w ∂unitWindow| ≤ _
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using h

#print axioms cubicSecondResidual_hasDerivAt
#print axioms cubicSecondResidual_derivative_bound
#print axioms cubicSecondResidual_lipschitz_scaled
#print axioms normalizedSecondThirdResidual_eq_integral
#print axioms normalizedSecondThirdResidual_lipschitz
end VarianceRadialError
