/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
import ShellHighDimScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
noncomputable section
open MeasureTheory Set ShellHighDimScalar ShellVarianceFourth
open scoped Interval
namespace ShellFourthRootScalar

/-- The scalar logarithmic radial variable itself, without geometric imports. -/
def rootLog (u v : ℝ) : ℝ := Real.log ((u+1)/v)

theorem rootLog_hasDerivAt {u v : ℝ} (hu : 0 < u+1) (hv : 0 < v) :
    HasDerivAt (rootLog u) (-v⁻¹) v := by
  have hd := (Real.hasDerivAt_log hv.ne').const_sub (Real.log (u+1))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with w hw
  exact Real.log_div hu.ne' (mem_Ioi.mp hw).ne'

theorem rootLog_moment_rec {u : ℝ} (hu : 0 < u) (k : ℕ) :
    (∫ v in u..(u+1), rootLog u v ^ (k+1)) =
      (k+1 : ℝ) * (∫ v in u..(u+1), rootLog u v ^ k)
        - u * rootLog u u ^ (k+1) := by
  have hU : 0 < u+1 := by linarith
  have hab : u ≤ u+1 := by linarith
  have hpos : ∀ v ∈ [[u, u+1]], 0 < v := by
    intro v hv
    rw [uIcc_of_le hab] at hv
    exact hu.trans_le hv.1
  have hc : ContinuousOn (rootLog u) [[u, u+1]] :=
     fun v hv => (rootLog_hasDerivAt hU (hpos v hv)).continuousAt.continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => v * rootLog u v ^ (k+1))
    (f' := fun v => rootLog u v ^ (k+1) - (k+1 : ℝ) * rootLog u v ^ k)
    (a := u) (b := u+1)
  have hderiv : ∀ v ∈ [[u, u+1]], HasDerivAt (fun v => v * rootLog u v ^ (k+1))
        (rootLog u v ^ (k+1) - (k+1 : ℝ) * rootLog u v ^ k) v := by
    intro v hv
    have hd := (hasDerivAt_id' v).mul ((rootLog_hasDerivAt hU (hpos v hv)).pow (k+1))
    have he : (id v) * ((↑(k+1) : ℝ) * rootLog u v ^ (k+1-1) * (-v⁻¹)) + 1 * rootLog u v ^ (k+1) =
        rootLog u v ^ (k+1) - (k+1 : ℝ) * rootLog u v ^ k := by
      simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp [(hpos v hv).ne']
      ring
    have hrew : 1 * (rootLog u v ^ (k+1)) + v * ((↑(k+1) : ℝ) * rootLog u v ^ (k+1-1) * (-v⁻¹)) =
      rootLog u v ^ (k+1) - (k+1 : ℝ) * rootLog u v ^ k := (add_comm _ _).trans he
    change HasDerivAt (fun v => v * rootLog u v ^ (k+1)) _ v at hd
    rwa [show (rootLog u ^ (k+1)) v = rootLog u v ^ (k+1) by rfl, hrew] at hd
  have hh := hFTC hderiv (((hc.pow (k+1)).sub (continuousOn_const.mul (hc.pow k))).intervalIntegrable)
  have hz : rootLog u (u+1) = 0 := by simp [rootLog, hU.ne']
  have h1 : IntervalIntegrable (fun v => rootLog u v ^ (k+1)) volume u (u+1) := (hc.pow (k+1)).intervalIntegrable
  have h2 : IntervalIntegrable (fun v => (k+1 : ℝ) * rootLog u v ^ k) volume u (u+1) := (continuousOn_const.mul (hc.pow k)).intervalIntegrable
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    hz, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_sub] at hh
  linarith

theorem rootLog_first_closed {u : ℝ} (hu : 0 < u) :
    (∫ v in u..u+1, rootLog u v) = 1-u*Real.log ((u+1)/u) := by
  have h := rootLog_moment_rec hu 0
  simpa [rootLog,pow_zero,intervalIntegral.integral_const] using h

theorem rootLog_second_closed {u : ℝ} (hu : 0 < u) :
    (∫ v in u..u+1, rootLog u v ^ 2) =
      2-2*u*Real.log ((u+1)/u)-u*(Real.log ((u+1)/u))^2 := by
  have h := rootLog_moment_rec hu 1
  norm_num at h
  rw [rootLog_first_closed hu] at h
  dsimp [rootLog] at h ⊢
  linarith

/-- The fourth coefficient evaluated at the unique positive second-order
minimizing log-radius ratio. This is an exact algebraic identity, not an
assertion of a fourth-order variance remainder. -/
theorem unscaledFourthCoeff_at_root {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    let u := volumeParameter r
    let H := Real.log (2*Real.sinh r)
    unscaled4 (∫ v in u..u+1, rootLog u v)
      (∫ v in u..u+1, rootLog u v^2)
      (∫ v in u..u+1, rootLog u v^3) (∫ v in u..u+1,rootLog u v^4) (Real.log (u+1)) =
      -(2/3)*H^3+(2*r^2-5/8)*H^2+(15*r^2/2-455/32)*H+11*r^4/24+289*r^2/32-16363/1024 := by
  dsimp only
  let u := volumeParameter r
  let e := Real.exp r
  have hu : 0<u := volumeParameter_pos hr
  have he : 0<e := Real.exp_pos _
  have hs : 0<Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hpar : parameter u=r := parameter_volumeParameter hr
  have hE2 : e^2=(u+1)/u := by
    dsimp [e]
    rw [pow_two,← Real.exp_add,show r+r=2*r by ring,← hpar]
    exact parameter_exp hu
  have huE : u*e^2=u+1 := by
    rw [hE2]
    field_simp [hu.ne']
  have hS : 2*Real.sinh r=1/(u*e) := by
    rw [Real.sinh_eq,Real.exp_neg]
    change 2*((e-e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hC : 2*Real.cosh r=(2*u+1)/(u*e) := by
    rw [Real.cosh_eq,Real.exp_neg]
    change 2*((e+e⁻¹)/2)=_
    field_simp [hu.ne',he.ne']
    linarith
  have hS' : Real.sinh r=(1/(u*e))/2 := by linarith
  have hC' : Real.cosh r=((2*u+1)/(u*e))/2 := by linarith
  have hco : zcoth r=r*(1+2*u) := by
    unfold zcoth
    rw [hS',hC']
    field_simp [hu.ne',he.ne']
    ring
  have hX : u*(2*r)=3/2-r := by linarith only [hco,hroot]
  have hZ : Real.log ((u+1)/u)=2*r := by unfold parameter at hpar; linarith only [hpar]
  have hL : Real.log (u+1)=r-Real.log (2*Real.sinh r) := by
    have hE : u+1=e/(2*Real.sinh r) := by
      rw [hS]
      field_simp [hu.ne',he.ne']
      nlinarith
    rw [hE,Real.log_div he.ne' (mul_ne_zero (by norm_num) hs.ne')]
    simp [e]
  have hj1 : (∫ v in u..u+1, rootLog u v)=r-1/2 := by
    rw [rootLog_first_closed hu,hZ,hX]
    ring
  have hj2 : (∫ v in u..u+1, rootLog u v^2)=2*r^2-r-1 := by
    rw [rootLog_second_closed hu,hZ]
    rw [show u*(2*r)^2=(2*r)*(u*(2*r)) by ring,hX]
    nlinarith only [hX]
  have hj3 : (∫ v in u..u+1, rootLog u v^3)=4*r^3-3*r-3 := by
    have hrec := rootLog_moment_rec hu 2
    norm_num at hrec
    rw [hrec,hj2,show rootLog u u=Real.log ((u+1)/u) from rfl,hZ,show u*(2*r)^3=(2*r)^2*(u*(2*r)) by ring,hX]
    ring
  have hj4 : (∫ v in u..u+1, rootLog u v^4)=8*r^4+4*r^3-12*r-12 := by
    have hrec := rootLog_moment_rec hu 3
    norm_num at hrec
    rw [hrec,hj3,show rootLog u u=Real.log ((u+1)/u) from rfl,hZ,show u*(2*r)^4=(2*r)^3*(u*(2*r)) by ring,hX]
    ring
  change unscaled4 (∫ v in u..u+1,rootLog u v)
    (∫ v in u..u+1,rootLog u v^2) (∫ v in u..u+1,rootLog u v^3)
    (∫ v in u..u+1,rootLog u v^4) (Real.log (u+1)) = _
  rw [hj1,hj2,hj3,hj4,hL]
  exact fixed_root_fourth_coeff_identity _ _

#print axioms rootLog_moment_rec
#print axioms unscaledFourthCoeff_at_root
end ShellFourthRootScalar
