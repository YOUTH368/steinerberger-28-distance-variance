/- SPDX-License-Identifier: MIT -/
import CanonicalFourNative
import UnitSharpIsometry
import UnitSharpCompleted

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal

namespace ShellCanonicalIso
open NativeLow.VarianceDFour NativeLow.DistanceVarianceSet

/-- Literal attained extended variance infimum for the actual native rank-four model. -/
theorem fixedSharpValue_fourNative (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=Space) v = ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal) := by
  let B : Set Space := ball 0 (volumeRadiusFour v)
  have hBv : (volume : Measure Space) B = v := volume_radius_four_vol hvt
  have hsharp (S : Set Space) (hS : MeasurableSet S) (hSV : (volume : Measure Space) S = v) :
      ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal) ≤
        pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S) =
        ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal) ↔
        ∃ z : Space, S =ᵐ[(volume : Measure Space)] ball z (volumeRadiusFour v)) :=
    explicit_sharp_evariance_four hv hvt S hS hSV
  have hval : pairExtendedVariance (fixedUniform v B) =
      ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal) :=
    (hsharp B measurableSet_ball hBv).2.mpr ⟨0,Filter.EventuallyEq.rfl⟩
  rw [fixedSharpValue_eq_of_min v B measurableSet_ball hBv
    (fun U hU hUV => hval.le.trans (hsharp U hU hUV).1),hval]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At every positive finite volume, the exact sharp coefficient in dimension
four is independent of the chosen real Hilbert-space model. -/
theorem fixedSharpValue_dim_four (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 4) :
    fixedSharpValue (E:=E) v =
      ENNReal.ofReal (((4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi))*Real.sqrt v.toReal) := by
  have heq : Module.finrank ℝ Space = Module.finrank ℝ E := by
    rw [hd,(WithLp.linearEquiv 2 ℝ (Transverse × ℝ)).finrank_eq,
      Module.finrank_prod,(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq,
      Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self]
  rw [←fixedSharpValue_eq_finrank heq v hv hvt,fixedSharpValue_fourNative v hv hvt]
  rfl

theorem fixedSharpCompletedValue_dim_four (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 4) :
    fixedSharpCompletedValue (E:=E) v =
      ENNReal.ofReal (((4/3-(16384/(4725*Real.pi))^2)*(Real.sqrt 2/Real.pi))*Real.sqrt v.toReal) := by
  rw [fixedSharpCompletedValue_eq,fixedSharpValue_dim_four v hv hvt hd]

#print axioms fixedSharpValue_fourNative
#print axioms fixedSharpValue_dim_four
#print axioms fixedSharpCompletedValue_dim_four
end ShellCanonicalIso
