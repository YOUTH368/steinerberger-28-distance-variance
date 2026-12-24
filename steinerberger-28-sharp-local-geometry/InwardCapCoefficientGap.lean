/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section

namespace InwardCapMoment

/-- The dimensionless ratio of the outward calibrated coefficient to the
inward cap coefficient is strictly below one in every dimension d≥2. -/
theorem scalar_cone_cap_ratio_lt_one {d : ℝ} (hd : 2 ≤ d) :
    (1+2/d)^((d-1)/2) / d^2 < 1 := by
  have hd0 : 0<d := by linarith
  have hx : 0<1+2/d := by positivity
  have hlog : Real.log (1+2/d) ≤ 2/d := by
    linarith [Real.log_le_sub_one_of_pos hx]
  have hmul := mul_le_mul_of_nonneg_right hlog (show 0≤(d-1)/2 by linarith)
  have hprod : (2/d)*((d-1)/2) < 1 := by
    field_simp [hd0.ne']
    linarith
  have harg : Real.log (1+2/d)*((d-1)/2) < 1 := hmul.trans_lt hprod
  have hexp := Real.exp_lt_exp.mpr harg
  rw [←Real.rpow_def_of_pos hx] at hexp
  apply (div_lt_one (by positivity : 0<d^2)).2
  exact hexp.trans (Real.exp_one_lt_three.trans (by nlinarith [sq_nonneg (d-2)]))

/-- Thus the gap persists with an explicit dimension-independent fraction. -/
theorem scalar_cone_cap_ratio_lt_three_quarters {d : ℝ} (hd : 2 ≤ d) :
    (1+2/d)^((d-1)/2) / d^2 < 3/4 := by
  have hd0 : 0<d := by linarith
  have hx : 0<1+2/d := by positivity
  have hlog : Real.log (1+2/d) ≤ 2/d := by
    linarith [Real.log_le_sub_one_of_pos hx]
  have hmul := mul_le_mul_of_nonneg_right hlog (show 0≤(d-1)/2 by linarith)
  have hprod : (2/d)*((d-1)/2) < 1 := by
    field_simp [hd0.ne']
    linarith
  have harg : Real.log (1+2/d)*((d-1)/2) < 1 := hmul.trans_lt hprod
  have hexp := Real.exp_lt_exp.mpr harg
  rw [←Real.rpow_def_of_pos hx] at hexp
  apply (div_lt_iff₀ (by positivity : 0<d^2)).2
  exact hexp.trans (Real.exp_one_lt_three.trans_le (by nlinarith [sq_nonneg (d-2)]))

/-- Exact coefficient formulas with a common positive transverse/ambient volume
ratio W. This is a scalar comparison, not an outward geometric theorem. -/
theorem cone_vs_cap_coefficient_gap {d W : ℝ} (hd : 2 ≤ d) (hW : 0 < W) :
    8*W*(Real.sqrt (2*(d+2)/d))^(d-1)/(d^2*(d+1)*(d+3)) <
      (3/4)*(2^((d+5)/2)*W/((d+1)*(d+3))) := by
  have hd0 : 0<d := by linarith
  let C := 2^((d+5)/2)*W/((d+1)*(d+3))
  let R := (1+2/d)^((d-1)/2)/d^2
  have hC : 0<C := by dsimp [C]; positivity
  have hR : R < 3/4 := scalar_cone_cap_ratio_lt_three_quarters hd
  have hbase : 2*(d+2)/d = 2*(1+2/d) := by field_simp
  have hpow : (Real.sqrt (2*(d+2)/d))^(d-1) =
      2^((d-1)/2)*(1+2/d)^((d-1)/2) := by
    rw [hbase,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    rw [show (1/2:ℝ)*(d-1)=(d-1)/2 by ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  have h2pow : (2:ℝ)^((d+5)/2) = 8*2^((d-1)/2) := by
    rw [show (d+5)/2=3+(d-1)/2 by ring,Real.rpow_add (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hEq : 8*W*(Real.sqrt (2*(d+2)/d))^(d-1)/(d^2*(d+1)*(d+3)) = R*C := by
    unfold R C
    rw [hpow,h2pow]
    field_simp
  rw [hEq]
  exact mul_lt_mul_of_pos_right hR hC

end InwardCapMoment
#print axioms InwardCapMoment.scalar_cone_cap_ratio_lt_one
#print axioms InwardCapMoment.scalar_cone_cap_ratio_lt_three_quarters

#print axioms InwardCapMoment.cone_vs_cap_coefficient_gap
