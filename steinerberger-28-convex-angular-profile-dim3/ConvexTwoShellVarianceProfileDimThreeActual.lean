/- SPDX-License-Identifier: MIT -/
import ConvexTwoShellVarianceProfileOfMoment
import DimThreeUnitBallSpecializationNarrow
import IsometryTransportCore
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transport squared-radius concavity of the explicit model potential to
any real inner-product space of dimension three. The subsequent moment
and convex geometry comparison stays native in E. -/
theorem actual_finrank_three_unitBall_comparison
    (hd : Module.finrank ℝ E = 3) : UnitBallMomentVarianceComparison E := by
  let M := VarianceDThree.Space
  let L : E ≃ₗᵢ[ℝ] M := modelIsometry (hd.trans VarianceDThree.finrank_space.symm)
  let e := L.symm (VarianceDThree.axis 1)
  have he : ‖e‖ = 1 := by
    change ‖L.symm (VarianceDThree.axis 1)‖ = 1
    rw [L.symm.norm_map]
    exact norm_axis_one
  have hpre : L ⁻¹' closedBall (0:M) 1 = closedBall (0:E) 1 := by
    rw [isometry_preimage_closedBall,map_zero]
  have hmap : (unitBallProb : Measure E).map L = unitBallProb := by
    change (normalizedVolume (closedBall (0:E) 1)).map L = normalizedVolume (closedBall (0:M) 1)
    rw [← hpre]
    exact normalizedVolume_map_isometry L _ isClosed_closedBall.measurableSet
  apply actual_unitBall_comparison_of_concavity e he
  apply threeBallActualClosedAxialPotential_concave.congr
  intro s _
  change (∫ z : M, ‖VarianceDThree.axis (Real.sqrt s)-z‖ ∂(unitBallProb : Measure M)) =
    ∫ z : E, ‖Real.sqrt s • e-z‖ ∂(unitBallProb : Measure E)
  rw [axis_eq_smul_axis_one, ← hmap, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [] with z
  have hnorm := L.norm_map (Real.sqrt s • e-z)
  rw [L.map_sub,L.map_smul,show L e = VarianceDThree.axis 1 by simp [e]] at hnorm
  exact hnorm

/-- Full two-shell profile for actual pair-distance variance in an
arbitrary three-dimensional real inner-product space; no additional
analytic or measurability hypotheses on the convex body. -/
theorem actual_finrank_three_variance_profile_deficit
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        VarianceCut.pairDistanceVariance (normalizedVolume B) *
          ConvexDistancePolarProfileRaw.twoShellProfile (3:ℝ) δ ≤
        VarianceCut.pairDistanceVariance (normalizedVolume K) -
          VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  have h := convex_centroid_ball_variance_profile_deficit_of_unitBallMoment K hConv hvol hfin
    (by omega) (actual_finrank_three_unitBall_comparison hd)
  norm_num [hd] at h
  exact h

#print axioms actual_finrank_three_unitBall_comparison
#print axioms actual_finrank_three_variance_profile_deficit
end ConvexDistancePolar
