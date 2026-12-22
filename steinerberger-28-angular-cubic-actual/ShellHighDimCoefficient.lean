/- SPDX-License-Identifier: MIT -/
import ShellHighDimScalar
import ShellLogMomentBounds

set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace VarianceRadialError

/-- Coefficient of d⁻² in the actual unnormalized shell variance expansion. -/
def actualHighDimCoefficient (u : ℝ) : ℝ :=
  let J1 := ∫ v in u..u+1, relativeLog u v
  let J2 := ∫ v in u..u+1, relativeLog u v ^ 2
  Real.log (u+1)+J2-J1^2-J1+7/16

theorem relativeLog_first_closed {u : ℝ} (hu : 0 < u) :
    (∫ v in u..u+1, relativeLog u v) = 1-u*Real.log ((u+1)/u) := by
  have h := relativeLog_moment_rec hu 0
  simpa [relativeLog,pow_zero,intervalIntegral.integral_const] using h

theorem relativeLog_second_closed {u : ℝ} (hu : 0 < u) :
    (∫ v in u..u+1, relativeLog u v ^ 2) =
      2-2*u*Real.log ((u+1)/u)-u*(Real.log ((u+1)/u))^2 := by
  have h := relativeLog_moment_rec hu 1
  norm_num at h
  rw [relativeLog_first_closed hu] at h
  dsimp [relativeLog] at h ⊢
  linarith

theorem actualHighDimCoefficient_eq_volume {u : ℝ} (hu : 0 < u) :
    actualHighDimCoefficient u = ShellHighDimScalar.volumeCoefficient u := by
  unfold actualHighDimCoefficient
  exact ShellHighDimScalar.momentCoefficient_eq_volume (relativeLog_first_closed hu) (relativeLog_second_closed hu)

theorem actualHighDimCoefficient_ball : actualHighDimCoefficient 0 = 7/16 := by
  unfold actualHighDimCoefficient
  dsimp only
  have h1 := relativeLog_ball_moment 1
  norm_num at h1
  have h2 := relativeLog_ball_moment 2
  norm_num [Nat.factorial] at h2
  norm_num
  rw [h1,h2]
  norm_num

/-- Unique global minimizer of the actual scalar coefficient on u ≥ 0,
strictly positive, including strict comparison with the ball. -/
theorem actualHighDimCoefficient_unique_min :
    ∃! u : ℝ, 0 ≤ u ∧ ∀ v ≥ 0, actualHighDimCoefficient u ≤ actualHighDimCoefficient v := by
  obtain ⟨r,hr,hrootUnique⟩ := ShellHighDimScalar.exists_unique_zcoth_root
  let u := ShellHighDimScalar.volumeParameter r
  obtain ⟨hu,hball,hall,hval⟩ := ShellHighDimScalar.volumeCoefficient_global_min hr.1 hr.2
  have he := actualHighDimCoefficient_eq_volume hu
  have hle (v : ℝ) (hv : 0 ≤ v) : actualHighDimCoefficient u ≤ actualHighDimCoefficient v := by
    rcases hv.eq_or_lt with h | h
    · subst v
      rw [actualHighDimCoefficient_ball,he]
      exact hball.le
    · rw [he,actualHighDimCoefficient_eq_volume h]
      exact (hall v h).1
  refine ⟨u,⟨hu.le,hle⟩,?_⟩
  intro v hv
  have hvu : actualHighDimCoefficient v = actualHighDimCoefficient u :=
    le_antisymm (hv.2 u hu.le) (hle v hv.1)
  rcases hv.1.eq_or_lt with h | h
  · subst v
    rw [actualHighDimCoefficient_ball,he] at hvu
    linarith
  · rw [actualHighDimCoefficient_eq_volume h,he] at hvu
    exact (hall v h).2.mp hvu.symm

/-- The actual coefficient takes its unique minimum at the explicitly
characterized logarithmic parameter, strictly below the ball. -/
theorem actualHighDimCoefficient_root_value {r : ℝ} (hr : 0 < r)
    (hroot : ShellHighDimScalar.zcoth r = 3/2) :
    let u := ShellHighDimScalar.volumeParameter r
    0 < u ∧ actualHighDimCoefficient u < actualHighDimCoefficient 0 ∧
      actualHighDimCoefficient u = r^2-Real.log (2*Real.sinh r)-5/16 := by
  dsimp only
  obtain ⟨hu,hball,_,hval⟩ := ShellHighDimScalar.volumeCoefficient_global_min hr hroot
  rw [actualHighDimCoefficient_eq_volume hu,actualHighDimCoefficient_ball]
  exact ⟨hu,hball,hval⟩

#print axioms relativeLog_first_closed
#print axioms relativeLog_second_closed
#print axioms actualHighDimCoefficient_eq_volume
#print axioms actualHighDimCoefficient_ball
#print axioms actualHighDimCoefficient_unique_min
#print axioms actualHighDimCoefficient_root_value

end VarianceRadialError
