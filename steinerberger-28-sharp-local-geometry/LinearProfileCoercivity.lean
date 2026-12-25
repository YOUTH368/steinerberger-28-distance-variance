/- SPDX-License-Identifier: MIT -/
import LinearVarianceConversionCutoff
import ExplicitUnitVarianceMomentConversion
import QuantitativeVarianceProfile
import SymmetricFiniteMomentResidual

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
theorem unit_variance_moment_conversion_linear_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (K:Set E) (hAdm:unitAdmissible K)
    (hPos:0<unitHausdorff K)
    (hSmall:unitHausdorff K<linearVarianceConversionCutoff e₀ γ) :
    0≤unitMomentRatio K ∧
      (unitVarianceConversionFactor E-γ)*unitMomentRatio K≤unitVarianceRatio K := by
  let k := unitVarianceConversionFactor E
  let B := closedBall (0:E) 1
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hAdm.1
  have hVL : (volume:Measure E) B=(volume:Measure E) (closure K) := hAdm.2.1.trans hVol.symm
  have hc0 : (∫ x:E,x ∂normalizedVolume (closure K))=0 := by rw [hLaw,hAdm.2.2]
  have hHL : hausdorffDist (closure K) B=unitHausdorff K := rfl
  obtain ⟨hG,hLoc⟩ := actual_convex_variance_local_leadingFactor_linear_cutoff hd e₀ he₀ hγ (closure K)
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


end SharpMomentGeometry
#print axioms SharpMomentGeometry.unit_variance_moment_conversion_linear_cutoff

set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine finite-scale quantitative rigidity with fully explicit
Hausdorff cutoff. There is no asymptotic/existential neighborhood in
this statement. The comparison uses the same analytic sharp k factor
and the exact profile residual penalty of degree d+1. -/
theorem variance_profile_coercivity_linear_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<linearVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    (unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-sharpUnitCoefficient e₀+
      γ*outwardSharpMomentCoefficient e₀+
      (unitVarianceConversionFactor E-γ)*h*outwardMomentErrorCoefficient e₀ := by
  let k := unitVarianceConversionFactor E
  let D := outwardSharpMomentCoefficient e₀
  let B := outwardMomentErrorCoefficient e₀
  have hCoef : sharpUnitCoefficient e₀=k*D := rfl
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  have hSmall : unitHausdorff K<linearVarianceConversionCutoff e₀ γ := hH.symm ▸ hCut
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  have hM := unit_moment_profile_residual_bound e₀ he₀ hd K hAdm hh hsmall hH e he hApex
  have hV := (unit_variance_moment_conversion_linear_cutoff e₀ he₀ hd hγ K hAdm hPos hSmall).2
  have hVr := (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hγk.le)).trans hV
  have hR := axisTopResidual_quantitative_truncated (closure K) hc hcv hd e he hh hsmall hi ho hApex x hx
  rw [profileResidualCoercivity_direction_independent e e₀ he he₀] at hR
  change (k-γ)*(D-h*B+axisTopResidual (closure K) e he h)≤unitVarianceRatio K at hVr
  change (k-γ)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-sharpUnitCoefficient e₀+γ*D+(k-γ)*h*B
  rw [hCoef]
  have hRq := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hγk.le)
  nlinarith only [hVr,hRq]

/-- Explicit finite-scale threshold for uniform profile closeness,
with the variance and geometric budget compared directly to ε^(d+1). -/
theorem variance_profile_small_of_budget_linear_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<linearVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-sharpUnitCoefficient e₀+
      γ*outwardSharpMomentCoefficient e₀+
      (unitVarianceConversionFactor E-γ)*h*outwardMomentErrorCoefficient e₀
      <(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
        ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := variance_profile_coercivity_linear_cutoff e₀ he₀ hd hγ hγk K hAdm hh hsmall hCut hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc := mul_nonneg (sub_nonneg.mpr hγk.le) (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.variance_profile_coercivity_linear_cutoff
#print axioms SharpMomentGeometry.variance_profile_small_of_budget_linear_cutoff

set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual symmetric finite-scale profile coercivity. The doubled lower
leading coefficient, doubled residual budget and doubled conversion loss
follow from the exact symmetric half-moment geometry. The Hausdorff
cutoff is fully explicit, with no existential neighborhood. -/
theorem symmetric_variance_profile_coercivity_linear_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<linearVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    2*(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*γ*outwardSharpMomentCoefficient e₀+
      2*(unitVarianceConversionFactor E-γ)*h*
        diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)) := by
  let k := unitVarianceConversionFactor E
  let D := outwardSharpMomentCoefficient e₀
  let B := diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ))
  have hCoef : sharpUnitCoefficient e₀=k*D := rfl
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  have hSmall : unitHausdorff K<linearVarianceConversionCutoff e₀ γ := hH.symm ▸ hCut
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  have hM := symmetric_unit_moment_profile_residual_bound e₀ he₀ hd K hAdm hSym hh hsmall hH e he hApex
  have hV := (unit_variance_moment_conversion_linear_cutoff e₀ he₀ hd hγ K hAdm hPos hSmall).2
  have hVr := (mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hγk.le)).trans hV
  have hR := axisTopResidual_quantitative_truncated (closure K) hc hcv hd e he hh hsmall hi ho hApex x hx
  rw [profileResidualCoercivity_direction_independent e e₀ he he₀] at hR
  change (k-γ)*(2*(D+axisTopResidual (closure K) e he h-h*B))≤unitVarianceRatio K at hVr
  change 2*(k-γ)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-2*sharpUnitCoefficient e₀+2*γ*D+2*(k-γ)*h*B
  rw [hCoef]
  have hRq := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hγk.le)
  nlinarith only [hVr,hRq]

/-- Uniform quantitative symmetric profile closeness under the fully
explicit finite-scale budget test. -/
theorem symmetric_variance_profile_small_of_budget_linear_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<linearVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*γ*outwardSharpMomentCoefficient e₀+
      2*(unitVarianceConversionFactor E-γ)*h*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)) <
      2*(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
        ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := symmetric_variance_profile_coercivity_linear_cutoff e₀ he₀ hd hγ hγk K hAdm hSym hh hsmall hCut hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc : 0≤2*(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hγk.le)) (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_coercivity_linear_cutoff
#print axioms SharpMomentGeometry.symmetric_variance_profile_small_of_budget_linear_cutoff
