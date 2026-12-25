/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeRadialLevel
import OutwardActualSharpMomentLower
set_option warningAsError true
noncomputable section
namespace OutwardTopGraph

/-- In dimension d the calibrated matching radius satisfies T²=2(d+2)/d. -/
theorem calibratedRadius_sq_eq {d : ℝ} (hd : 0<d) :
    (calibratedRadius d)^2=2*(d+2)/d := by
  unfold calibratedRadius
  exact Real.sq_sqrt (by positivity)

theorem calibratedRadius_sq_gt_two {d : ℝ} (hd : 0<d) :
    2<(calibratedRadius d)^2 := by
  rw [calibratedRadius_sq_eq hd]
  apply (lt_div_iff₀ hd).2
  linarith

/-- Exact depth of the negative minimum in the calibrated dimension-d
profile. The signed radial excess is normalized by twice the Hausdorff
height, so no extra factor of two occurs in this expression. -/
theorem calibratedNegativeDepth_dimension {d : ℝ} (hd : 0<d) :
    calibratedNegativeDepth (calibratedRadius d)=1/(d*(d+2)) := by
  let T := calibratedRadius d
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have he : calibratedNegativeDepth T = (T^2-2)^2/(8*T^2) := by
    unfold calibratedNegativeDepth
    field_simp
    ring
  change calibratedNegativeDepth T=_
  rw [he]
  have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd
  rw [hT2]
  have hd2 : (d+2)≠0 := by positivity
  field_simp [hd.ne',hd2]
  ring

/-- Dimension-specific scalar negative level: the admissible depth interval
is exactly (0, 1/(d(d+2))), with both roots strictly interior to T. -/
theorem calibratedNegativeDimension_radius_spec {d τ:ℝ}
    (hd : 0<d) (hτ : 0<τ) (hτhi : τ<1/(d*(d+2))) :
    let T := calibratedRadius d
    0<calibratedNegativeInnerRadius T τ ∧
    calibratedNegativeInnerRadius T τ<calibratedNegativeOuterRadius T τ ∧
    calibratedNegativeOuterRadius T τ<T ∧
    calibratedRadialValue T (calibratedNegativeInnerRadius T τ) = -τ ∧
    calibratedRadialValue T (calibratedNegativeOuterRadius T τ) = -τ ∧
    ∀ u:ℝ, 0≤u → (calibratedRadialValue T u≤-τ ↔
      calibratedNegativeInnerRadius T τ≤u ∧ u≤calibratedNegativeOuterRadius T τ) := by
  dsimp only
  apply calibrated_negative_radial_level_radius_spec
    (by unfold calibratedRadius; positivity) (calibratedRadius_sq_gt_two hd) hτ
  rw [calibratedNegativeDepth_dimension hd]
  exact hτhi

end OutwardTopGraph
#print axioms OutwardTopGraph.calibratedRadius_sq_eq
#print axioms OutwardTopGraph.calibratedRadius_sq_gt_two
#print axioms OutwardTopGraph.calibratedNegativeDepth_dimension
#print axioms OutwardTopGraph.calibratedNegativeDimension_radius_spec
