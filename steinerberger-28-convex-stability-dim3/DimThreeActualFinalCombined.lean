import DimThreeIsometryTransportConditional
/- SPDX-License-Identifier: MIT -/
import UnitBallConvexVarianceStabilityNarrow
import DimThreeUnitBallSpecializationNarrow
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
theorem actual_convex_three_centroid_ball_variance_quadratic_deficit
    (K : Set VarianceDThree.Space) (hConv : Convex ℝ K) (hvol : (volume : Measure VarianceDThree.Space) K ≠ 0)
    (hfin : (volume : Measure VarianceDThree.Space) K ≠ ∞) :
    let a := ∫ x : VarianceDThree.Space, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure VarianceDThree.Space).real (B \ K) / (volume : Measure VarianceDThree.Space).real B
      (volume : Measure VarianceDThree.Space) B = (volume : Measure VarianceDThree.Space) K ∧
        (2 * ((Module.finrank ℝ VarianceDThree.Space : ℝ) + 2) / (Module.finrank ℝ VarianceDThree.Space : ℝ) ^ 2) *
            VarianceCut.pairDistanceVariance (normalizedVolume B) * δ ^ 2 ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  exact convex_centroid_ball_variance_quadratic_deficit_of_unitBallMoment K hConv hvol hfin (by rw [VarianceDThree.finrank_space]; omega)
    dimThree_actual_unitBall_comparison



#print axioms actual_convex_three_centroid_ball_variance_quadratic_deficit
end ConvexDistancePolar
/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Quantitative convex stability in arbitrary real dimension three.
The actual IID pair-distance variance and actual normalized Haar measure
are used; no measurability, potential comparison, or model hypotheses remain. -/
theorem actual_finrank_three_variance_quadratic_deficit
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hcv : Convex ℝ K)
    (h0 : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (10/9:ℝ) * VarianceCut.pairDistanceVariance (normalizedVolume B) * δ^2 ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  exact actual_finrank_three_variance_quadratic_deficit_of_model
    actual_convex_three_centroid_ball_variance_quadratic_deficit hd K hcv h0 hfin

#print axioms actual_finrank_three_variance_quadratic_deficit
end ConvexDistancePolar
