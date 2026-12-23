/- SPDX-License-Identifier: MIT -/
import ConvexTwoShellVarianceProfileDimThreeActual
import ConvexTwoShellProfileQuarticScalarLift
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact profile strictly improves the quadratic lower bound whenever
the missing-volume fraction is positive in dimension three. -/
theorem twoShellProfile_dimThree_strictly_improves_quadratic {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (10/9:ℝ)*δ^2 < ConvexDistancePolarProfileRaw.twoShellProfile (3:ℝ) δ := by
  have h := twoShellProfile_quartic_lower (d := 3) (by norm_num) hδ0.le hδ1
  norm_num at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (pow_pos hδ0 4))) h

/-- Explicit positive quartic improvement in dimension three on the actual
convex pair-distance variance deficit. -/
theorem actual_finrank_three_variance_quartic_deficit
    (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        VarianceCut.pairDistanceVariance (normalizedVolume B) *
          ((10/9:ℝ)*δ^2 + (10/243:ℝ)*δ^4) ≤
        VarianceCut.pairDistanceVariance (normalizedVolume K) -
          VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hProfile⟩ :=
    actual_finrank_three_variance_profile_deficit hd K hConv hvol hfin
  let B := closedBall a r
  let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
  have hBfin : (volume : Measure E) B ≠ ∞ := measure_closedBall_lt_top.ne
  have hBpos : (volume : Measure E) B ≠ 0 :=
    (measure_closedBall_pos (volume : Measure E) a hr).ne'
  have hν : 0 < (volume : Measure E).real B := ENNReal.toReal_pos hBpos hBfin
  have hδ0 : 0 ≤ δ := div_nonneg measureReal_nonneg hν.le
  have hδ1 : δ ≤ 1 := (div_le_one hν).mpr (measureReal_mono sdiff_subset hBfin)
  have hVB : 0 ≤ VarianceCut.pairDistanceVariance (normalizedVolume B) :=
    haarPairDistanceVariance_closedBall_nonneg a r hr
  have hQ := twoShellProfile_quartic_lower (d := 3) (by norm_num) hδ0 hδ1
  norm_num at hQ
  exact ⟨r,hr,hV,(mul_le_mul_of_nonneg_left hQ hVB).trans hProfile⟩

#print axioms twoShellProfile_dimThree_strictly_improves_quadratic
#print axioms actual_finrank_three_variance_quartic_deficit
end ConvexDistancePolar
