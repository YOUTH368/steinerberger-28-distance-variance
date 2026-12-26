/- SPDX-License-Identifier: MIT -/
import FourNativeSlice10
import CanonicalBallIsometry
import CanonicalModelDispatch
import CanonicalShapeMaster

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal

namespace ShellCanonicalIso
open NativeLow.VarianceDFour NativeLow.DistanceVarianceSet

theorem canonicalBallAt_fourNative (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=Space) v := by
  apply canonicalBallAt_of_open_sharp_iff v hv hvt (volumeRadiusFour v)
    (volume_radius_four_pos hv hvt)
    (ENNReal.ofReal (sharpConstantFour*Real.sqrt v.toReal))
    (volume_radius_four_vol hvt)
  intro S hS hSv
  exact explicit_sharp_evariance_four hv hvt S hS hSv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem canonicalBallAt_dim_four (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 4) : CanonicalBallAt (E:=E) v := by
  have heq : Module.finrank ℝ Space = Module.finrank ℝ E := by
    rw [hd,(WithLp.linearEquiv 2 ℝ (Transverse × ℝ)).finrank_eq,
      Module.finrank_prod,(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq,
      Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self]
  exact canonicalBallAt_of_isometry (sameFinrankIsometry heq) v hv hvt
    (canonicalBallAt_fourNative v hv hvt)

theorem canonicalShapeAt_dim_four (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 4) : CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro _
    exact canonicalBallAt_dim_four v hv hvt hd
  · intro h
    omega

#print axioms canonicalBallAt_fourNative
#print axioms canonicalBallAt_dim_four
#print axioms canonicalShapeAt_dim_four
end ShellCanonicalIso
