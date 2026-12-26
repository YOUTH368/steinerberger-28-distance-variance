/- SPDX-License-Identifier: MIT -/
import UnitSharpIsometry
import CanonicalLineNative
import UnitSharpCompleted
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso

/-- The literal actual sharp infimum on the line, at all positive finite
physical volumes, is the classical interval variance. -/
theorem fixedSharpValue_line (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    fixedSharpValue (E:=ℝ) v = ENNReal.ofReal (v.toReal^2/18) := by
  let l := v.toReal
  have hl : 0 < l := ENNReal.toReal_pos hv hvt
  have hh (S : Set ℝ) (hS : MeasurableSet S) (hSv : (volume : Measure ℝ) S=v) :
      ENNReal.ofReal (l^2/18) ≤ pairExtendedVariance (fixedUniform v S) ∧
        (pairExtendedVariance (fixedUniform v S)=ENNReal.ofReal (l^2/18) ↔
          ∃ b : ℝ, S=ᵐ[(volume : Measure ℝ)] Ioc b (b+l)) := by
    have h' := DistanceVarianceGini.line_uniform_extendedVariance_sharp_iff hl hS
      (show (volume : Measure ℝ) S=ENNReal.ofReal l by rw [hSv]; exact (ENNReal.ofReal_toReal hvt).symm)
    rw [fixedUniform_eq_uniformLine v hv hvt S]
    exact h'
  let B : Set ℝ := Ioc 0 l
  have hBm : MeasurableSet B := measurableSet_Ioc
  have hBV : (volume : Measure ℝ) B=v := by
    unfold B
    rw [Real.volume_Ioc,sub_zero,show l=v.toReal from rfl,ENNReal.ofReal_toReal hvt]
  have hBval : pairExtendedVariance (fixedUniform v B)=ENNReal.ofReal (l^2/18) := by
    apply (hh B hBm hBV).2.mpr
    refine ⟨0,?_⟩
    rw [zero_add]
    exact Filter.EventuallyEq.rfl
  have hopt (S : Set ℝ) (hS : MeasurableSet S) (hSV : (volume : Measure ℝ) S=v) :
      pairExtendedVariance (fixedUniform v B)≤pairExtendedVariance (fixedUniform v S) := by
    rw [hBval]
    exact (hh S hS hSV).1
  rw [fixedSharpValue_eq_of_min v B hBm hBV hopt,hBval]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact sharp value in every one-dimensional real Euclidean ambient. -/
theorem fixedSharpValue_dim_one (hd : Module.finrank ℝ E=1)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpValue (E:=E) v=ENNReal.ofReal (v.toReal^2/18) := by
  rw [fixedSharpValue_eq_finrank (E:=E) (F:=ℝ) (by simp [hd]) v hv hvt]
  exact fixedSharpValue_line v hv hvt

/-- The completed Lebesgue problem has exactly the same sharp coefficient. -/
theorem fixedSharpCompletedValue_dim_one (hd : Module.finrank ℝ E=1)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpCompletedValue (E:=E) v=ENNReal.ofReal (v.toReal^2/18) := by
  rw [fixedSharpCompletedValue_eq v,fixedSharpValue_dim_one hd v hv hvt]

theorem completed_unitSharpCoefficient_dim_one (hd : Module.finrank ℝ E=1) :
    (fixedSharpCompletedValue (E:=E) 1).toReal=1/18 := by
  rw [fixedSharpCompletedValue_dim_one hd 1 one_ne_zero ENNReal.one_ne_top]
  norm_num

#print axioms fixedSharpValue_line
#print axioms fixedSharpValue_dim_one
#print axioms fixedSharpCompletedValue_dim_one
#print axioms completed_unitSharpCoefficient_dim_one
end ShellCanonicalIso
