/- SPDX-License-Identifier: MIT -/
import ConvexAngularVarianceFullProfile
import ActualStrongRadiusComparison
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actual_finrank_ge_four_unitBall_comparison
    (hd : 4 ≤ Module.finrank ℝ E) : UnitBallMomentVarianceComparison E := by
  intro α β _ _ ν _ hα hβ hα₂ hβ₂ hαc hβc hrot hs0 hsI hmpos hLaw hmap
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e,he⟩ := exists_norm_eq (E := E) (show 0 ≤ (1:ℝ) from zero_le_one)
  exact VarianceMixture.pair_variance_ge_of_radius_law_sameMoment α β (unitBallProb : Measure E)
    ν hα hβ hα₂ hβ₂ hαc hβc hd hrot hs0 hsI hmpos e he hLaw hmap
#print axioms actual_finrank_ge_four_unitBall_comparison
theorem actual_finrank_ge_four_variance_angular_profile
    (hd : 4 ≤ Module.finrank ℝ E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        VarianceCut.pairDistanceVariance (normalizedVolume B) *
          angularPowerProfile (1+2/(Module.finrank ℝ E:ℝ)) δ ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  exact convex_variance_deficit_angularProfile_of_criterion (by omega) (actual_finrank_ge_four_unitBall_comparison hd)
    K hConv hvol hfin
#print axioms actual_finrank_ge_four_variance_angular_profile
end ConvexDistancePolar
