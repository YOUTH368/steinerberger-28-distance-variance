/- SPDX-License-Identifier: MIT -/
import HighRegularizedConcavityReconstructed
import DimThreeComparisonCriterionNarrow
import UnitBallMomentComparison
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter VarianceCut
open VarianceMixtureScalar RadiusLawFubini
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_finrank_ge_four_unitBall_comparison_reconstructed
    (hd : 4 ≤ Module.finrank ℝ E) : UnitBallMomentVarianceComparison E := by
  intro α β _ _ ν _ hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos hLaw hmap
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e,he⟩ := exists_norm_eq (E := E) (show 0 ≤ (1:ℝ) from zero_le_one)
  have hConc : ConcaveOn ℝ (Ici 0) (fun s => distancePotential β (Real.sqrt s • e)) :=
    (VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius β hβ hd hrot e he).concaveOn
  exact VarianceMixture.pair_variance_ge_of_radius_law_given_concavity α β (unitBallProb : Measure E)
    ν hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos e he hConc hLaw hmap
#print axioms actual_finrank_ge_four_unitBall_comparison_reconstructed
end ConvexDistancePolar
