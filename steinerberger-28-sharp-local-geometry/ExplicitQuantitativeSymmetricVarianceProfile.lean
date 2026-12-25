/- SPDX-License-Identifier: MIT -/
import SymmetricFiniteMomentResidual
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
theorem symmetric_variance_profile_coercivity_with_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<explicitVarianceConversionCutoff e₀ γ)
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
  have hSmall : unitHausdorff K<explicitVarianceConversionCutoff e₀ γ := hH.symm ▸ hCut
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  have hM := symmetric_unit_moment_profile_residual_bound e₀ he₀ hd K hAdm hSym hh hsmall hH e he hApex
  have hV := (unit_variance_moment_conversion_with_cutoff e₀ he₀ hd hγ K hAdm hPos hSmall).2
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
theorem symmetric_variance_profile_small_of_budget_with_cutoff
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hCut:h<explicitVarianceConversionCutoff e₀ γ)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*γ*outwardSharpMomentCoefficient e₀+
      2*(unitVarianceConversionFactor E-γ)*h*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)) <
      2*(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
        ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := symmetric_variance_profile_coercivity_with_cutoff e₀ he₀ hd hγ hγk K hAdm hSym hh hsmall hCut hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc : 0≤2*(unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hγk.le)) (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_coercivity_with_cutoff
#print axioms SharpMomentGeometry.symmetric_variance_profile_small_of_budget_with_cutoff
