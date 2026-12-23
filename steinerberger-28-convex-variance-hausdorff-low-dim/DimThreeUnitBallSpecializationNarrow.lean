/- SPDX-License-Identifier: MIT -/
import UnitBallMomentComparison
import DimThreeComparisonCriterionNarrow
import DimThreeScaledPotential
set_option warningAsError true
noncomputable section
open Set MeasureTheory VarianceCut

namespace ConvexDistancePolar
open VarianceMixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- It suffices to check squared-radius concavity of the normalized uniform
unit-ball potential on one unit axis; scaling and rotational invariance give
the comparison criterion for all positive dilations. -/
theorem actual_unitBall_comparison_of_concavity (e : E) (he : ‖e‖ = 1)
    (hC : ConcaveOn ℝ (Ici 0) (fun s : ℝ =>
      ∫ z : E, ‖Real.sqrt s • e-z‖ ∂(unitBallProb : Measure E))) :
    UnitBallMomentVarianceComparison E := by
  intro α β hαprob hβprob ν hνprob hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos hLaw hmap
  apply pair_variance_ge_of_radius_law_given_concavity α β (unitBallProb : Measure E) ν
    hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos e he ?_ hLaw hmap
  rw [hmap]
  exact scaled_radius_potential_concave _ _ (Real.sqrt_pos.2 hmpos) hC

open VarianceDThree
theorem dimThree_actual_unitBall_comparison : UnitBallMomentVarianceComparison Space := by
  apply actual_unitBall_comparison_of_concavity (axis 1) norm_axis_one
  apply threeBallActualClosedAxialPotential_concave.congr
  intro s _
  dsimp only
  rw [axis_eq_smul_axis_one (Real.sqrt s)]
  rfl

#print axioms actual_unitBall_comparison_of_concavity
#print axioms dimThree_actual_unitBall_comparison
end ConvexDistancePolar
