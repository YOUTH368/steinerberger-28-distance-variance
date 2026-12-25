/- SPDX-License-Identifier: MIT -/
import ExplicitVarianceConversionCutoff
import UniformVarianceMomentConversion
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact finite-scale conversion for the genuine admissible normalized
body, using the explicit Hausdorff cutoff rather than an existential
eventual neighborhood. Applies regardless of which branch attains the
Hausdorff distance. -/
theorem unit_variance_moment_conversion_with_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (K:Set E) (hAdm:unitAdmissible K)
    (hPos:0<unitHausdorff K)
    (hSmall:unitHausdorff K<explicitVarianceConversionCutoff e₀ γ) :
    0≤unitMomentRatio K ∧
      (unitVarianceConversionFactor E-γ)*unitMomentRatio K≤unitVarianceRatio K := by
  let k := unitVarianceConversionFactor E
  let B := closedBall (0:E) 1
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hAdm.1
  have hVL : (volume:Measure E) B=(volume:Measure E) (closure K) := hAdm.2.1.trans hVol.symm
  have hc0 : (∫ x:E,x ∂normalizedVolume (closure K))=0 := by rw [hLaw,hAdm.2.2]
  have hHL : hausdorffDist (closure K) B=unitHausdorff K := rfl
  obtain ⟨hG,hLoc⟩ := actual_convex_variance_local_explicitLeadingFactor_with_cutoff hd e₀ he₀ hγ (closure K)
    isClosed_closure hcv hc.isBounded hVL.symm hc0 (hHL ▸ hSmall)
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume (closure K))-(∫ x:E,‖x‖^2 ∂(unitBallProb:Measure E))
  let P := (unitHausdorff K)^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hPos _
  change 0≤G at hG
  change (k-γ)*G≤VarianceCut.pairDistanceVariance (normalizedVolume (closure K))-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E) at hLoc
  unfold unitMomentRatio unitVarianceRatio
  rw [←hLaw,←mul_div_assoc]
  exact ⟨div_nonneg hG hP.le,div_le_div_of_nonneg_right hLoc hP.le⟩

/-- Finite-scale true moment residual budget at a genuine outward apex,
with the original explicit O(h) geometric correction. -/
theorem unit_moment_profile_residual_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hH:unitHausdorff K=h)
    (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K) :
    outwardSharpMomentCoefficient e₀-h*outwardMomentErrorCoefficient e₀+
      axisTopResidual (closure K) e he h≤unitMomentRatio K := by
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hAdm.1
  have hV : (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) (closure K) := hAdm.2.1.trans hVol.symm
  have hM := actual_outward_sharp_moment_residual_lower (closure K) hc hcv hd hV e he hh hsmall hi ho hApex
  rw [outward_coefficient_direction_independent e e₀ he he₀,
    outward_error_direction_independent e e₀ he he₀,hLaw] at hM
  unfold unitMomentRatio
  rw [hH]
  exact hM

end SharpMomentGeometry
#print axioms SharpMomentGeometry.unit_variance_moment_conversion_with_cutoff
#print axioms SharpMomentGeometry.unit_moment_profile_residual_bound
