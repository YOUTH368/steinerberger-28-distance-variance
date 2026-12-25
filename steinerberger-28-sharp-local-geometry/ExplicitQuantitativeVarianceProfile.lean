/- SPDX-License-Identifier: MIT -/
import ExplicitUnitVarianceMomentConversion
import QuantitativeVarianceProfile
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
theorem variance_profile_coercivity_with_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<explicitVarianceConversionCutoff e₀ γ)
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
  have hSmall : unitHausdorff K<explicitVarianceConversionCutoff e₀ γ := hH.symm ▸ hCut
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  have hM := unit_moment_profile_residual_bound e₀ he₀ hd K hAdm hh hsmall hH e he hApex
  have hV := (unit_variance_moment_conversion_with_cutoff e₀ he₀ hd hγ K hAdm hPos hSmall).2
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
theorem variance_profile_small_of_budget_with_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<explicitVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-sharpUnitCoefficient e₀+
      γ*outwardSharpMomentCoefficient e₀+
      (unitVarianceConversionFactor E-γ)*h*outwardMomentErrorCoefficient e₀
      <(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
        ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := variance_profile_coercivity_with_cutoff e₀ he₀ hd hγ hγk K hAdm hh hsmall hCut hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc := mul_nonneg (sub_nonneg.mpr hγk.le) (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.variance_profile_coercivity_with_cutoff
#print axioms SharpMomentGeometry.variance_profile_small_of_budget_with_cutoff
