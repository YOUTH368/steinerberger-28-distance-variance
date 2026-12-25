/- SPDX-License-Identifier: MIT -/
import CanonicalLineNative
import CanonicalBallIsometry
import CanonicalModelDispatch
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem canonicalBallAt_dim_one (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd:Module.finrank ℝ E=1) : CanonicalBallAt (E:=E) v := by
  have heq : Module.finrank ℝ ℝ=Module.finrank ℝ E := by simp [hd]
  exact canonicalBallAt_of_isometry (sameFinrankIsometry heq) v hv hvt
    (canonicalBallAt_line v hv hvt)
#print axioms canonicalBallAt_dim_one
end ShellCanonicalIso
