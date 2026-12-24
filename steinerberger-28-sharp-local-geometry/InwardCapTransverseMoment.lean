/- SPDX-License-Identifier: MIT -/
import UnitBallConvexVarianceStabilityNarrow
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace InwardCapMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact weighted radial defect over a transverse Haar ball. -/
theorem transverse_weighted_ball (r : ℝ) (hr : 0 ≤ r)
    (hm : 0 < Module.finrank ℝ E) :
    (∫ x : E in closedBall (0:E) r, (r^2-‖x‖^2)) =
      (2 / ((Module.finrank ℝ E : ℝ)+2)) *
        (volume : Measure E).real (closedBall (0:E) 1) *
        r^(Module.finrank ℝ E+2) := by
  let B := closedBall (0:E) r
  let m := Module.finrank ℝ E
  let μ := (volume : Measure E).restrict B
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hI : Integrable (fun x : E => ‖x‖^2) μ := by
    change IntegrableOn (fun x : E => ‖x‖^2) B volume
    simpa only [dist_zero_right] using
      ConvexDistancePolar.integrableOn_dist_sq_of_subset_closedBall B
        isClosed_closedBall.measurableSet 0 r Subset.rfl measure_closedBall_lt_top.ne
  change (∫ x : E, (r^2-‖x‖^2) ∂μ) = _
  rw [integral_sub (integrable_const _) hI, integral_const]
  rw [smul_eq_mul]
  have hμ : μ.real univ = (volume : Measure E).real B := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ]
  rw [hμ]
  change (volume : Measure E).real B * r^2 - (∫ x : E in B, ‖x‖^2) = _
  have hM := ConvexDistancePolar.integral_norm_sq_closedBall_center_zero (E:=E) r hr hm
  change (∫ x : E in B, ‖x‖^2) =
    (m:ℝ)/((m:ℝ)+2)*(volume : Measure E).real B*r^2 at hM
  rw [hM]
  have hvol : (volume : Measure E).real B =
      r^m * (volume : Measure E).real (closedBall (0:E) 1) := by
    unfold B m
    exact Measure.addHaar_real_closedBall' volume 0 hr
  rw [hvol]
  change _ = (2 / ((m:ℝ)+2)) * _ * r^(m+2)
  rw [pow_add]
  have hden : (m:ℝ)+2 ≠ 0 := by positivity
  field_simp
  ring

/-- Cross-section formula in the squared-radius parametrization. -/
theorem transverse_weighted_sqrt_ball (A : ℝ) (hA : 0 ≤ A)
    (hm : 0 < Module.finrank ℝ E) :
    (∫ x : E in closedBall (0:E) (Real.sqrt A), (A-‖x‖^2)) =
      (2 / ((Module.finrank ℝ E : ℝ)+2)) *
        (volume : Measure E).real (closedBall (0:E) 1) *
        A^(((Module.finrank ℝ E : ℝ)+2)/2) := by
  have hh := transverse_weighted_ball (E:=E) (Real.sqrt A) (Real.sqrt_nonneg A) hm
  rw [Real.sq_sqrt hA] at hh
  have hpow : (Real.sqrt A)^(Module.finrank ℝ E+2) =
      A^(((Module.finrank ℝ E : ℝ)+2)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA]
    push_cast
    congr 1
    ring
  rw [hpow] at hh
  exact hh

end InwardCapMoment

#print axioms InwardCapMoment.transverse_weighted_ball
#print axioms InwardCapMoment.transverse_weighted_sqrt_ball
