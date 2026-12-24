/- SPDX-License-Identifier: MIT -/
import UnitBallConvexVarianceStabilityNarrow
import ConvexTwoShellProfileIndependent

set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem variance_profile_gap_of_cross_moment
    {VK VB mK mB P : ℝ} (hB : 0 < mB) (hVB : 0 ≤ VB)
    (hcross : VB*mK ≤ VK*mB)
    (hdef : mB*P ≤ mK-mB) :
    VB*P ≤ VK-VB := by
  apply (mul_le_mul_iff_left₀ hB).mp
  nlinarith only [mul_le_mul_of_nonneg_left hdef hVB, hcross]

theorem haarPairDistanceVariance_profile_of_cross_moment
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 0 < Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hcross :
      haarPairDistanceVariance (haarUniform (closedBall a r)) *
          (∫ x : E, dist x a ^ 2 ∂haarUniform K) ≤
        haarPairDistanceVariance (haarUniform K) *
          (∫ x : E, dist x a ^ 2 ∂haarUniform (closedBall a r))) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    haarPairDistanceVariance (haarUniform B) *
      ConvexDistancePolarProfileRaw.twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
      haarPairDistanceVariance (haarUniform K) - haarPairDistanceVariance (haarUniform B) := by
  dsimp only
  have hdR : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hm := haarUniform_closedBall_dist_sq a r hr hd
  have hmp : 0 < ∫ x : E, dist x a ^ 2 ∂haarUniform (closedBall a r) := by
    rw [hm]
    positivity
  apply variance_profile_gap_of_cross_moment hmp (haarPairDistanceVariance_closedBall_nonneg a r hr) hcross
  rw [hm]
  have hraw := ConvexDistancePolarProfileRaw.haarUniform_dist_secondMoment_deficit_ge_twoShell_profile
    K hK hb a r hr hd hvol
  change ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r^2 *
    ConvexDistancePolarProfileRaw.twoShellProfile (Module.finrank ℝ E : ℝ)
      ((volume : Measure E).real (closedBall a r \ K) / (volume : Measure E).real (closedBall a r)) ≤
      (∫ x : E, dist x a ^ 2 ∂haarUniform K) - (∫ x : E, dist x a ^ 2 ∂haarUniform (closedBall a r)) at hraw
  rw [hm] at hraw
  exact hraw
#print axioms variance_profile_gap_of_cross_moment
#print axioms haarPairDistanceVariance_profile_of_cross_moment
end ConvexDistancePolar
