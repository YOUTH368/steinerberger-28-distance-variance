/- SPDX-License-Identifier: MIT -/
import UnitSharpLine
import CompletedMainPlanar
import CompletedMainThree
import UnitSharpFour
import Mathlib.Analysis.Real.Pi.Bounds
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ShellCanonicalIso

/-- Explicit unit-volume sharp coefficients in the ball regime. The default
value outside the range is only a totalization, not a high-dimensional claim. -/
def explicitLowCoefficient : ℕ → ℝ
  | 1 => 1/18
  | 2 => (1-(128/(45*Real.pi))^2)/Real.pi
  | 3 => (174/1225)*(3/(4*Real.pi))^(2/3:ℝ)
  | 4 => (4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi)
  | _ => 0

/-- Strict positivity of the literal fourth-dimensional coefficient. -/
theorem explicitLowCoefficient_four_pos : 0 < explicitLowCoefficient 4 := by
  have hp : 0 < (4725:ℝ)*Real.pi := by positivity
  have hq : (16384:ℝ)/(4725*Real.pi) < 23/20 := by
    apply (div_lt_iff₀ hp).mpr
    linarith [Real.pi_gt_d2]
  have hqn : 0 ≤ (16384:ℝ)/(4725*Real.pi) := by positivity
  have hsq : ((16384:ℝ)/(4725*Real.pi))^2 < (23/20:ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 23/20 + (16384:ℝ)/(4725*Real.pi) by linarith)]
  change 0 < (4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi)
  exact mul_pos (by linarith) (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Lebesgue-completed unit-volume variance infimum equals the
literal c_d for every real Euclidean ambient in dimensions 1 through 4. -/
theorem completed_unitSharpCoefficient_dim_le_four
    (hd₀ : 0 < Module.finrank ℝ E) (hd₄ : Module.finrank ℝ E ≤ 4) :
    (fixedSharpCompletedValue (E:=E) 1).toReal =
      explicitLowCoefficient (Module.finrank ℝ E) := by
  have h : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 ∨
      Module.finrank ℝ E = 3 ∨ Module.finrank ℝ E = 4 := by omega
  rcases h with h | h | h | h
  · rw [h]
    exact completed_unitSharpCoefficient_dim_one h
  · rw [h]
    exact completed_unitSharpCoefficient_dim_two h
  · rw [h]
    exact completed_unitSharpCoefficient_dim_three h
  · rw [h,fixedSharpCompletedValue_dim_four 1 one_ne_zero ENNReal.one_ne_top h]
    simp only [ENNReal.toReal_one, Real.sqrt_one, mul_one]
    exact ENNReal.toReal_ofReal explicitLowCoefficient_four_pos.le

#print axioms explicitLowCoefficient_four_pos
#print axioms completed_unitSharpCoefficient_dim_le_four
end ShellCanonicalIso
