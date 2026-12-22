/- SPDX-License-Identifier: MIT -/
import ShellThirdVarianceAlgebra
import ShellHighDimCoefficient
set_option warningAsError true
noncomputable section
open ShellHighDimScalar ShellVarianceThird
namespace VarianceRadialError

/-- The third coefficient evaluated at the unique positive second-order
minimizing log-radius ratio. This is an exact algebraic identity, not an
assertion of a third-order variance remainder. -/
theorem unscaledThirdCoeff_at_root {r : ℝ} (hr : 0<r) (hroot : zcoth r=3/2) :
    let u := volumeParameter r
    let H := Real.log (2*Real.sinh r)
    unscaledThirdCoeff (∫ v in u..u+1, relativeLog u v)
      (∫ v in u..u+1, relativeLog u v^2)
      (∫ v in u..u+1, relativeLog u v^3) (Real.log (u+1)) =
      H^2-2*H*r^2+5*H/8-15*r^2/4+455/64 := by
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
  have hj1 : (∫ v in u..u+1, relativeLog u v)=r-1/2 := by
    rw [relativeLog_first_closed hu,hZ,hX]
    ring
  have hj2 : (∫ v in u..u+1, relativeLog u v^2)=2*r^2-r-1 := by
    rw [relativeLog_second_closed hu,hZ]
    rw [show u*(2*r)^2=(2*r)*(u*(2*r)) by ring,hX]
    nlinarith only [hX]
  have hj3 : (∫ v in u..u+1, relativeLog u v^3)=4*r^3-3*r-3 := by
    have hrec := relativeLog_moment_rec hu 2
    norm_num at hrec
    rw [hrec,hj2,show relativeLog u u=Real.log ((u+1)/u) from rfl,hZ,show u*(2*r)^3=(2*r)^2*(u*(2*r)) by ring,hX]
    ring
  change unscaledThirdCoeff (∫ v in u..u+1,relativeLog u v)
    (∫ v in u..u+1,relativeLog u v^2) (∫ v in u..u+1,relativeLog u v^3)
    (Real.log (u+1)) = _
  rw [hj1,hj2,hj3,hL]
  unfold unscaledThirdCoeff varianceThirdCoeff varianceSecondCoeff
  ring

#print axioms unscaledThirdCoeff_at_root
end VarianceRadialError
