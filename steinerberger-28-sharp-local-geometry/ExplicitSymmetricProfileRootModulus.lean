/- SPDX-License-Identifier: MIT -/
import ExplicitProfileRootModulus
import ExplicitSymmetricProfileSqrtHeightRate
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit root modulus for the actual centrally symmetric calibrated
profile. Its left coefficient has the expected doubling from the two
tip budget, and the right error is the corresponding doubled budget. -/
theorem symmetric_variance_profile_root_modulus_sqrt_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    let A := unitVarianceConversionFactor E*profileResidualCoercivity e₀
    let B := unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*Real.sqrt h
    let p := ((Module.finrank ℝ E+1:ℕ):ℝ)⁻¹
    0≤B ∧ min |axisTopDeviation (closure K) e he h x| 1≤(B/A)^p ∧
      (B<A→|axisTopDeviation (closure K) e he h x|≤(B/A)^p) := by
  dsimp only
  have hk := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hQ := symmetric_variance_profile_coercivity_sqrt_height e₀ he₀ hd K hAdm hSym hh hSmall hH e he hApex x hx
  exact truncated_profile_power_implies_root (abs_nonneg _) (mul_pos hk hc) (by omega) hQ

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_root_modulus_sqrt_height
