/- SPDX-License-Identifier: MIT -/
import ConvexTwoShellVarianceProfileBridge
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_convex_centroid_ball_variance_profile_deficit_of_unitBallMoment
    (K : Set E) (hK : MeasurableSet K) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞)
    (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        pairDistanceVariance (normalizedVolume B) *
            ConvexDistancePolarProfileRaw.twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hcross⟩ := convex_finiteVolume_variance_secondMoment_ge_centroid_ball_unitBall
    K hConv hvol hfin (by omega) hAnalytic
  have hb := convex_isBounded_of_positive_finite_volume K hK hConv hvol hfin
  let B := closedBall a r
  have hcross' :
      haarPairDistanceVariance (haarUniform B) * (∫ x : E, dist x a ^ 2 ∂haarUniform K) ≤
        haarPairDistanceVariance (haarUniform K) * (∫ x : E, dist x a ^ 2 ∂haarUniform B) := by
    change pairDistanceVariance (normalizedVolume B) * (∫ x : E, dist x a ^ 2 ∂normalizedVolume K) ≤
      pairDistanceVariance (normalizedVolume K) * (∫ x : E, dist x a ^ 2 ∂normalizedVolume B)
    simpa only [dist_eq_norm] using hcross
  exact ⟨r,hr,hV,haarPairDistanceVariance_profile_of_cross_moment K hK hb a r hr (by omega) hV hcross'⟩

/-- Actual pair-distance variance has a profile gap on arbitrary convex
bodies of the same positive finite volume in dimension at least two, under the unit-ball comparison criterion.
Here δ is the missing fraction of the equal-volume centroid ball. -/
theorem convex_centroid_ball_variance_profile_deficit_of_unitBallMoment
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        pairDistanceVariance (normalizedVolume B) *
            ConvexDistancePolarProfileRaw.twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  have hae : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hConv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hdiff (S : Set E) : (volume : Measure E).real (S \ closure K) =
      (volume : Measure E).real (S \ K) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    change (x ∈ S ∧ x ∉ closure K) = (x ∈ S ∧ x ∉ K)
    exact congrArg (fun p : Prop => x ∈ S ∧ ¬p) hx
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  obtain ⟨r,hr,hBall,hGap⟩ := measurable_convex_centroid_ball_variance_profile_deficit_of_unitBallMoment
    (closure K) isClosed_closure.measurableSet hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin) hd hAnalytic
  rw [hmap,hV] at hBall
  rw [hmap, hdiff] at hGap
  exact ⟨r,hr,hBall,hGap⟩


#print axioms convex_centroid_ball_variance_profile_deficit_of_unitBallMoment
end ConvexDistancePolar
