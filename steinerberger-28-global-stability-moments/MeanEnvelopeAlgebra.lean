/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
namespace QuantitativeBathtub

/-- If a fixed-mean variational envelope has a shell competitor whose
parameter has quadratic growth and whose pair mean is locally Lipschitz,
the mean-discrepancy square is controlled by the pure energy deficit. -/
theorem mean_deviation_sq_of_shell_gap {κ L E u ustar t tstar a : ℝ}
    (hκ : 0 < κ) (_hL : 0 ≤ L)
    (hgap : κ*(u-ustar)^2+(a-t)^2 ≤ E)
    (hLip : |a-tstar| ≤ L*|u-ustar|) :
    (t-tstar)^2 ≤ (2+2*L^2/κ)*E := by
  have hEu : κ*(u-ustar)^2 ≤ E := by linarith [sq_nonneg (a-t)]
  have hEt : (a-t)^2 ≤ E := by linarith [mul_nonneg hκ.le (sq_nonneg (u-ustar))]
  have hE : 0 ≤ E := (sq_nonneg (a-t)).trans hEt
  have hsq : (a-tstar)^2 ≤ L^2*(u-ustar)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg (a-tstar)) hLip 2
    rwa [mul_pow,sq_abs,sq_abs] at h
  have hu : (u-ustar)^2 ≤ E/κ := (le_div_iff₀ hκ).mpr (by simpa [mul_comm] using hEu)
  have ha := hsq.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg L))
  have ht : (t-tstar)^2 ≤ 2*(a-t)^2+2*(a-tstar)^2 := by
    nlinarith [sq_nonneg ((t-a)-(a-tstar))]
  calc
    _ ≤ 2*(a-t)^2+2*(a-tstar)^2 := ht
    _ ≤ 2*E+2*(L^2*(E/κ)) := by linarith
    _ = (2+2*L^2/κ)*E := by ring

theorem pure_gap_from_joint {E mass meanGap C K : ℝ}
    (hC : 0 ≤ C) (hJoint : mass^2 ≤ 8*C*(E+meanGap^2))
    (hMean : meanGap^2 ≤ K*E) :
    mass^2 ≤ 8*C*(1+K)*E := by
  calc
    _ ≤ 8*C*(E+meanGap^2) := hJoint
    _ ≤ 8*C*(E+K*E) := mul_le_mul_of_nonneg_left (show E+meanGap^2 ≤ E+K*E by linarith) (by positivity)
    _ = _ := by ring

#print axioms mean_deviation_sq_of_shell_gap
#print axioms pure_gap_from_joint
end QuantitativeBathtub
