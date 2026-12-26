/- SPDX-License-Identifier: MIT -/
import ThreeNativeSlice04
import CanonicalBallIsometry
import CanonicalModelDispatch
import CanonicalShapeMaster

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal

namespace ShellCanonicalIso
open NativeLow.VarianceDThree

theorem fixedUniform_eq_threeNative (v : ℝ≥0∞) (S : Set Space)
    (hV : (volume : Measure Space) S = v) :
    fixedUniform v S = threeUniformOn S := by
  unfold fixedUniform threeUniformOn
  rw [Measure.restrict_smul,hV]

theorem canonicalBallAt_threeNative (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=Space) v := by
  let r := (v.toReal/(4*Real.pi/3))^(1/3:ℝ)
  have hq : 0 < v.toReal/(4*Real.pi/3) := div_pos (ENNReal.toReal_pos hv hvt) (by positivity)
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hrv : (4*Real.pi/3)*r^3 = v.toReal := by
    unfold r
    rw [←Real.rpow_mul_natCast hq.le]
    norm_num
    field_simp [Real.pi_ne_zero]
  have hV : (volume : Measure Space) (ball (0:Space) r) = v := by
    rw [volume_three_ball hr,hrv,ENNReal.ofReal_toReal hvt]
  apply canonicalBallAt_of_open_sharp_iff v hv hvt r hr
    (ENNReal.ofReal (threeSharpVarianceCoefficient * v.toReal^(2/3:ℝ))) hV
  intro S hS hSv
  have hS0 : (volume : Measure Space) S ≠ 0 := by simpa only [hSv] using hv
  have hST : (volume : Measure Space) S ≠ ∞ := by simpa only [hSv] using hvt
  have hh := three_finite_volume_set_sharp_evariance S hS hS0 hST
  dsimp only at hh
  rw [Measure.real,hSv] at hh
  rw [fixedUniform_eq_threeNative v S hSv]
  exact hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem canonicalBallAt_dim_three (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 3) : CanonicalBallAt (E:=E) v := by
  have heq : Module.finrank ℝ Space = Module.finrank ℝ E := by
    rw [hd,(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq,
        Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self]
  exact canonicalBallAt_of_isometry (sameFinrankIsometry heq) v hv hvt
    (canonicalBallAt_threeNative v hv hvt)

theorem canonicalShapeAt_dim_three (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 3) : CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro _
    exact canonicalBallAt_dim_three v hv hvt hd
  · intro h
    omega

#print axioms fixedUniform_eq_threeNative
#print axioms canonicalBallAt_threeNative
#print axioms canonicalBallAt_dim_three
#print axioms canonicalShapeAt_dim_three
end ShellCanonicalIso
