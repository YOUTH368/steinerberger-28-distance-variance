/- SPDX-License-Identifier: MIT -/
import CanonicalThreeNative
import UnitSharpIsometry
import CanonicalDomainInfimum
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
namespace ShellCanonicalIso
open NativeLow.VarianceDThree

/-- Explicit dimension-three coefficient of the unit-volume extended
variance, with no normalization or shape premise. -/
def threeSharpCoefficient : ℝ :=
  (174/1225) * (3/(4*Real.pi))^(2/3:ℝ)

theorem threeSharpCoefficient_pos : 0 < threeSharpCoefficient := by
  unfold threeSharpCoefficient
  positivity

/-- The fixed-volume literal Borel infimum is the explicit native value. -/
theorem fixedSharpValue_threeNative (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpValue (E:=Space) v =
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) := by
  let r := (v.toReal/(4*Real.pi/3))^(1/3:ℝ)
  have hq : 0 < v.toReal/(4*Real.pi/3) := div_pos (ENNReal.toReal_pos hv hvt) (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [←Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hV : (volume : Measure Space) (ball (0:Space) r)=v := by
    rw [volume_three_ball hr,hrv,ENNReal.ofReal_toReal hvt]
  have hh (S : Set Space) (hS : MeasurableSet S)
      (hSv : (volume : Measure Space) S=v) :
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) ≤
        pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S)=
        ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) ↔
        ∃ z : Space, S=ᵐ[(volume : Measure Space)] ball z r) := by
    have hS0 : (volume : Measure Space) S≠0 := by simpa only [hSv] using hv
    have hST : (volume : Measure Space) S≠∞ := by simpa only [hSv] using hvt
    have h := three_finite_volume_set_sharp_evariance S hS hS0 hST
    dsimp only at h
    rw [Measure.real,hSv] at h
    rw [fixedUniform_eq_threeNative v S hSv]
    exact h
  let B : Set Space := ball 0 r
  have hBval : pairExtendedVariance (fixedUniform v B) =
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) :=
    (hh B measurableSet_ball hV).2.mpr ⟨0,Filter.EventuallyEq.rfl⟩
  have hmin (S : Set Space) (hS : MeasurableSet S)
      (hSv : (volume : Measure Space) S=v) :
      pairExtendedVariance (fixedUniform v B)≤pairExtendedVariance (fixedUniform v S) := by
    rw [hBval]
    exact (hh S hS hSv).1
  rw [fixedSharpValue_eq_of_min v B measurableSet_ball hV hmin,hBval]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fixedSharpValue_dim_three (hd : Module.finrank ℝ E=3)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpValue (E:=E) v =
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) := by
  have heq : Module.finrank ℝ E = Module.finrank ℝ Space := by
    rw [hd,(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq,
        Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self]
  rw [fixedSharpValue_eq_finrank (E:=E) (F:=Space) heq v hv hvt]
  exact fixedSharpValue_threeNative v hv hvt

theorem fixedSharpCompletedValue_dim_three (hd : Module.finrank ℝ E=3)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedSharpCompletedValue (E:=E) v =
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) := by
  rw [fixedSharpCompletedValue_eq v,fixedSharpValue_dim_three hd v hv hvt]

theorem completed_unitSharpCoefficient_dim_three (hd : Module.finrank ℝ E=3) :
    (fixedSharpCompletedValue (E:=E) 1).toReal=threeSharpCoefficient := by
  rw [fixedSharpCompletedValue_dim_three hd 1 one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one,Real.one_rpow,mul_one,
    ENNReal.toReal_ofReal threeSharpCoefficient_pos.le]

/-- The original open connected domain infimum, in every three-dimensional
real Euclidean ambient, equals the explicit attained value. -/
theorem fixedDomainValue_dim_three (hd : Module.finrank ℝ E=3)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    fixedDomainValue (E:=E) v =
      ENNReal.ofReal (threeSharpCoefficient * v.toReal^(2/3:ℝ)) := by
  rw [(fixedDomainValue_eq_of_canonical (by omega) v hv hvt
    (canonicalShapeAt_dim_three v hv hvt hd)).1,
    fixedSharpCompletedValue_dim_three hd v hv hvt]

#print axioms threeSharpCoefficient_pos
#print axioms fixedSharpValue_threeNative
#print axioms fixedSharpValue_dim_three
#print axioms fixedSharpCompletedValue_dim_three
#print axioms completed_unitSharpCoefficient_dim_three
#print axioms fixedDomainValue_dim_three
end ShellCanonicalIso
