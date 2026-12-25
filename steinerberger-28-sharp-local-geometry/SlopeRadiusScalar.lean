/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
namespace SharpMomentGeometry

/-- Slope corresponding to a positively oriented unit ray whose rescaled
transverse radius is r. The denominator must be positive for geometric use. -/
def raySlopeRadius (h r:ℝ) : ℝ :=
  Real.sqrt h*r/Real.sqrt (1-h*r^2)

theorem raySlopeRadius_nonneg {h r:ℝ} (hr:0≤r) : 0≤raySlopeRadius h r := by
  unfold raySlopeRadius
  positivity

/-- Exact slope ordering on the interior of the scaled disk. -/
theorem raySlopeRadius_strictMono {h a b:ℝ} (hh:0<h) (ha:0≤a) (hab:a<b)
    (hb:h*b^2<1) : raySlopeRadius h a<raySlopeRadius h b := by
  have hb0 : 0<b := ha.trans_lt hab
  have hsq : a^2<b^2 := (sq_lt_sq₀ ha hb0.le).2 hab
  have hhSq : h*a^2<h*b^2 := mul_lt_mul_of_pos_left hsq hh
  have hden0 : 0<Real.sqrt (1-h*b^2) := Real.sqrt_pos.2 (by linarith)
  have hdena : 0<Real.sqrt (1-h*a^2) := Real.sqrt_pos.2 (by linarith)
  have hdenle : Real.sqrt (1-h*b^2)≤Real.sqrt (1-h*a^2) := Real.sqrt_le_sqrt (by linarith)
  unfold raySlopeRadius
  calc
    _ ≤ Real.sqrt h*a/Real.sqrt (1-h*b^2) :=
      div_le_div_of_nonneg_left (by positivity) hden0 hdenle
    _ < _ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (Real.sqrt_pos.2 hh)) hden0

theorem raySlopeRadius_mono {h a b:ℝ} (hh:0<h) (ha:0≤a) (hab:a≤b)
    (hb:h*b^2<1) : raySlopeRadius h a≤raySlopeRadius h b := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  · exact (raySlopeRadius_strictMono hh ha h hb).le

theorem raySlopeRadius_axial_cutoff {h b:ℝ} (hh:0<h) (hb:h*b^2<1) :
    (Real.sqrt (1-h*b^2))^2*(1+raySlopeRadius h b^2)=1 := by
  have hden : 0<Real.sqrt (1-h*b^2) := Real.sqrt_pos.2 (by linarith)
  unfold raySlopeRadius
  rw [div_pow,mul_pow,Real.sq_sqrt hh.le]
  field_simp
  nlinarith only [Real.sq_sqrt (show 0≤1-h*b^2 by linarith)]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.raySlopeRadius_nonneg
#print axioms SharpMomentGeometry.raySlopeRadius_strictMono
#print axioms SharpMomentGeometry.raySlopeRadius_mono
#print axioms SharpMomentGeometry.raySlopeRadius_axial_cutoff
