/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set
namespace ShellHighDimScalar

def zcoth (z : ℝ) : ℝ := z * Real.cosh z / Real.sinh z
def coefficient (z : ℝ) : ℝ :=
  zcoth z - z^2/(Real.sinh z)^2 - Real.log (2*Real.sinh z) + 7/16

theorem zcoth_strictMono : StrictMonoOn zcoth (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x hx
    exact ((continuous_id.mul Real.continuous_cosh).continuousAt.div Real.continuous_sinh.continuousAt
       (Real.sinh_pos_iff.mpr hx).ne').continuousWithinAt
  · intro x hx
    rw [interior_Ioi,mem_Ioi] at hx
    have hp := Real.sinh_pos_iff.mpr hx
    have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).div (Real.hasDerivAt_sinh x) hp.ne'
    change HasDerivAt zcoth _ x at hd
    rw [hd.deriv]
    apply div_pos _ (sq_pos_of_pos hp)
    have h1 := Real.cosh_sq_sub_sinh_sq x
    have h2 := Real.self_lt_sinh_iff.2 (show 0 < 2*x by positivity)
    rw [Real.sinh_two_mul] at h2
    change 0 < (1*Real.cosh x+x*Real.sinh x)*Real.sinh x-(x*Real.cosh x)*Real.cosh x
    have he : x*(Real.cosh x^2-Real.sinh x^2)=x := by rw [h1,mul_one]
    nlinarith only [h2,he]

theorem coefficient_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt coefficient (z/(Real.sinh z)^2*(2*zcoth z-3)) z := by
  have hs := Real.sinh_pos_iff.mpr hz
  have hsc := Real.hasDerivAt_sinh z
  have hcc := Real.hasDerivAt_cosh z
  have hzc := ((hasDerivAt_id z).mul hcc).div hsc hs.ne'
  have hrat := ((hasDerivAt_id z).pow 2).div (hsc.pow 2) (pow_ne_zero _ hs.ne')
  have hlog := (hsc.const_mul 2).log (mul_ne_zero (by norm_num) hs.ne')
  have hf := ((hzc.sub hrat).sub hlog).add_const (7/16)
  convert hf using 1
  case e'_4 => rfl
  case e'_5 => rfl
  case e'_8 => rfl
  case e'_9 =>
    simp only [zcoth, id_eq, Pi.mul_apply, Pi.pow_apply, Nat.reduceSubDiff, Nat.cast_ofNat, pow_one, one_mul, mul_one]
    field_simp [hs.ne']
    have h := Real.cosh_sq_sub_sinh_sq z
    nlinarith [congrArg (fun a : ℝ => a*z) h]

theorem coefficient_min_of_root {r : ℝ} (hr : 0 < r) (hroot : zcoth r = 3/2) :
    ∀ z > 0, coefficient r ≤ coefficient z ∧ (coefficient r = coefficient z ↔ z=r) := by
  have hneg : StrictAntiOn coefficient (Ioc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 r)
    · intro z hz
      exact (coefficient_hasDerivAt hz.1).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(coefficient_hasDerivAt hz.1).deriv]
      apply mul_neg_of_pos_of_neg (div_pos hz.1 (sq_pos_of_pos (Real.sinh_pos_iff.mpr hz.1)))
      have h := zcoth_strictMono hz.1 hr hz.2
      linarith
  have hpos : StrictMonoOn coefficient (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici r)
    · intro z hz
      exact (coefficient_hasDerivAt (hr.trans_le hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(coefficient_hasDerivAt (hr.trans hz)).deriv]
      apply mul_pos (div_pos (hr.trans hz) (sq_pos_of_pos (Real.sinh_pos_iff.mpr (hr.trans hz))))
      have h := zcoth_strictMono hr (hr.trans hz) hz
      linarith
  intro z hz
  rcases lt_trichotomy z r with h | h | h
  · have h' := hneg (show z ∈ Ioc 0 r from ⟨hz,h.le⟩) (show r ∈ Ioc 0 r from ⟨hr,le_rfl⟩) h
    exact ⟨h'.le,by simp [ne_of_lt h,ne_of_lt h']⟩
  · subst z
    simp
  · have h' := hpos (show r ∈ Ici r from mem_Ici.mpr le_rfl) (show z ∈ Ici r from h.le) h
    exact ⟨h'.le,by simp [ne_of_gt h,ne_of_lt h']⟩

theorem coefficient_at_root {r : ℝ} (hr : 0 < r) (hroot : zcoth r = 3/2) :
    coefficient r = r^2 - Real.log (2*Real.sinh r) - 5/16 := by
  have hs := Real.sinh_pos_iff.mpr hr
  have h := Real.cosh_sq_sub_sinh_sq r
  have he : r^2/(Real.sinh r)^2 = (zcoth r)^2-r^2 := by
    unfold zcoth
    field_simp [hs.ne']
    nlinarith [congrArg (fun x : ℝ => x*r^2) h]
  unfold coefficient
  rw [he,hroot]
  ring

#print axioms zcoth_strictMono
#print axioms coefficient_hasDerivAt
#print axioms coefficient_min_of_root
#print axioms coefficient_at_root

theorem zcoth_one_lt : zcoth 1 < 3/2 := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (2:ℝ) by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  have hE : 5 < Real.exp 1 ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
    linarith
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  unfold zcoth
  rw [one_mul]
  apply (div_lt_iff₀ hs).mpr
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp [he.ne']
  nlinarith

theorem zcoth_three_halves_gt : (3/2:ℝ) < zcoth (3/2) := by
  have hpos : 0 < (3/2:ℝ) := by norm_num
  have hs := Real.sinh_pos_iff.mpr hpos
  have hc : Real.sinh (3/2) < Real.cosh (3/2) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith [Real.exp_pos (-(3/2))]
  unfold zcoth
  apply (lt_div_iff₀ hs).mpr
  exact mul_lt_mul_of_pos_left hc hpos

/-- Existence and uniqueness of the coefficient's critical parameter. -/
theorem exists_unique_zcoth_root : ∃! z : ℝ, 0 < z ∧ zcoth z = 3/2 := by
  have hC : ContinuousOn zcoth (Icc 1 (3/2)) := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    exact ((continuous_id.mul Real.continuous_cosh).continuousAt.div Real.continuous_sinh.continuousAt
      (Real.sinh_pos_iff.mpr hxp).ne').continuousWithinAt
  obtain ⟨z,hz,hroot⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 3/2) hC
    (show (3/2:ℝ) ∈ Icc (zcoth 1) (zcoth (3/2)) from ⟨zcoth_one_lt.le,zcoth_three_halves_gt.le⟩)
  have hzp : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  refine ⟨z, ⟨hzp,hroot⟩, ?_⟩
  intro y hy
  exact zcoth_strictMono.injOn hy.1 hzp (hy.2.trans hroot.symm)

#print axioms exists_unique_zcoth_root


def parameter (u : ℝ) : ℝ := Real.log ((u+1)/u)/2
def volumeParameter (z : ℝ) : ℝ := (Real.exp (2*z)-1)⁻¹
def volumeCoefficient (u : ℝ) : ℝ :=
  Real.log (u+1)+u*Real.log ((u+1)/u)-u*(u+1)*Real.log ((u+1)/u)^2+7/16

theorem parameter_pos {u : ℝ} (hu : 0 < u) : 0 < parameter u := by
  unfold parameter
  exact div_pos (Real.log_pos ((one_lt_div hu).mpr (by linarith))) (by norm_num)

theorem volumeParameter_pos {z : ℝ} (hz : 0 < z) : 0 < volumeParameter z := by
  unfold volumeParameter
  exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

theorem parameter_exp {u : ℝ} (hu : 0 < u) :
    Real.exp (2*parameter u) = (u+1)/u := by
  unfold parameter
  rw [show 2*(Real.log ((u+1)/u)/2)=Real.log ((u+1)/u) by ring]
  exact Real.exp_log (by positivity)

theorem volumeParameter_parameter {u : ℝ} (hu : 0 < u) :
    volumeParameter (parameter u) = u := by
  unfold volumeParameter
  rw [parameter_exp hu]
  rw [show ((u+1)/u)-1 = u⁻¹ by field_simp [hu.ne']; ring, inv_inv]

theorem parameter_volumeParameter {z : ℝ} (hz : 0 < z) :
    parameter (volumeParameter z) = z := by
  have he : Real.exp (2*z)-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
  have h : (volumeParameter z+1)/volumeParameter z = Real.exp (2*z) := by
    unfold volumeParameter
    field_simp [he]
    ring
  unfold parameter
  rw [h, Real.log_exp]
  ring

/-- The exact algebraic transformation from volume parameter to log-ratio parameter. -/
theorem volumeCoefficient_eq_coefficient {u : ℝ} (hu : 0 < u) :
    volumeCoefficient u = coefficient (parameter u) := by
  let z := parameter u
  let e := Real.exp z
  have hz : 0 < z := parameter_pos hu
  have he : 0 < e := Real.exp_pos _
  have hs : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have he2 : e^2 = (u+1)/u := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add, show z+z=2*z by ring]
    exact parameter_exp hu
  have huE : u*e^2 = u+1 := by
    rw [he2]
    field_simp [hu.ne']
  have hS : 2*Real.sinh z = 1/(u*e) := by
    rw [Real.sinh_eq, Real.exp_neg]
    change 2*((e-e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hC : 2*Real.cosh z = (2*u+1)/(u*e) := by
    rw [Real.cosh_eq, Real.exp_neg]
    change 2*((e+e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hS' : Real.sinh z = (1/(u*e))/2 := by linarith
  have hC' : Real.cosh z = ((2*u+1)/(u*e))/2 := by linarith
  have hcoth : zcoth z = z*(1+2*u) := by
    unfold zcoth
    rw [hS',hC']
    field_simp [hu.ne',he.ne']
    ring
  have hcsch : z^2/(Real.sinh z)^2 = 4*u*(u+1)*z^2 := by
    rw [hS']
    field_simp [hu.ne',he.ne']
    nlinarith [congrArg (fun x : ℝ => x*(u*z^2)) huE]
  have hLog : Real.log (u+1) = z-Real.log (2*Real.sinh z) := by
    have hE : u+1 = e/(2*Real.sinh z) := by
      rw [hS]
      field_simp [hu.ne',he.ne']
      nlinarith
    rw [hE, Real.log_div he.ne' (mul_ne_zero (by norm_num) hs.ne')]
    simp [e]
  have hZ : Real.log ((u+1)/u) = 2*z := by dsimp [z,parameter]; ring
  change volumeCoefficient u = coefficient z
  unfold coefficient volumeCoefficient
  rw [hcoth,hcsch,hLog,hZ]
  ring

/-- Simplification of the coefficient from its first two logarithmic moments. -/
theorem momentCoefficient_eq_volume {u j1 j2 : ℝ}
    (h1 : j1 = 1-u*Real.log ((u+1)/u))
    (h2 : j2 = 2-2*u*Real.log ((u+1)/u)-u*(Real.log ((u+1)/u))^2) :
    Real.log (u+1)+j2-j1^2-j1+7/16 = volumeCoefficient u := by
  rw [h1,h2]
  unfold volumeCoefficient
  ring

theorem coefficient_one_lt_ball : coefficient 1 < 7/16 := by
  let u := volumeParameter 1
  have hu : 0 < u := volumeParameter_pos (by norm_num)
  have hz : parameter u = 1 := parameter_volumeParameter (by norm_num)
  have hL : Real.log ((u+1)/u) = 2 := by
    have h := hz
    unfold parameter at h
    linarith
  have he := volumeCoefficient_eq_coefficient hu
  rw [hz] at he
  rw [← he]
  unfold volumeCoefficient
  rw [hL]
  have hl := Real.log_le_sub_one_of_pos (show 0 < u+1 by positivity)
  nlinarith [sq_nonneg u]

/-- The unique positive-hole scalar minimizer strictly improves the ball
coefficient and has the stated exact hyperbolic value. -/
theorem volumeCoefficient_global_min {r : ℝ} (hr : 0 < r) (hroot : zcoth r = 3/2) :
    0 < volumeParameter r ∧
    volumeCoefficient (volumeParameter r) < 7/16 ∧
    (∀ u > 0, volumeCoefficient (volumeParameter r) ≤ volumeCoefficient u ∧
       (volumeCoefficient (volumeParameter r) = volumeCoefficient u ↔ u = volumeParameter r)) ∧
    volumeCoefficient (volumeParameter r) = r^2-Real.log (2*Real.sinh r)-5/16 := by
  have hv := volumeParameter_pos hr
  have hvc := volumeCoefficient_eq_coefficient hv
  rw [parameter_volumeParameter hr] at hvc
  refine ⟨hv,?_,?_,?_⟩
  · rw [hvc]
    exact ((coefficient_min_of_root hr hroot 1 (by norm_num)).1).trans_lt coefficient_one_lt_ball
  · intro u hu
    rw [hvc,volumeCoefficient_eq_coefficient hu]
    have h := coefficient_min_of_root hr hroot (parameter u) (parameter_pos hu)
    refine ⟨h.1, h.2.trans ?_⟩
    constructor
    · intro he
      rw [← he, volumeParameter_parameter hu]
    · intro he
      rw [he, parameter_volumeParameter hr]
  · rw [hvc,coefficient_at_root hr hroot]

#print axioms volumeCoefficient_eq_coefficient
#print axioms momentCoefficient_eq_volume
#print axioms coefficient_one_lt_ball
#print axioms volumeCoefficient_global_min

end ShellHighDimScalar
