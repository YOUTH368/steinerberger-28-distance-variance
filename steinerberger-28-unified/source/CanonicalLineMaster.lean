/- SPDX-License-Identifier: MIT -/
import CanonicalLineAnySpace
import CanonicalShapeMaster
set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem canonicalShapeAt_dim_one (v:ℝ≥0∞) (hv:v≠0) (hvt:v≠∞)
    (hd:Module.finrank ℝ E=1) : CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro _
    exact canonicalBallAt_dim_one v hv hvt hd
  · intro h
    omega
#print axioms canonicalShapeAt_dim_one
end ShellCanonicalIso
