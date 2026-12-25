/- SPDX-License-Identifier: MIT -/
import ExplicitQuantitativeSymmetricVarianceProfile
import ExplicitProfileSqrtHeightRate
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct finite-scale symmetric profile rigidity with the doubled
sharp coefficient. All conversion tolerance has been eliminated in
favor of the explicit O(√h) correction. The statement applies at
any chosen genuine attaining tip in the centrally symmetric class. -/
theorem symmetric_variance_profile_coercivity_sqrt_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    unitVarianceConversionFactor E*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*Real.sqrt h := by
  let γ:=100*Real.sqrt h
  obtain ⟨hγ,hγk2,hγk,hγ1,hh64,hhS,hCut⟩ := variance_sqrt_height_conversion_parameters e₀ he₀ hd hh hSmall
  change 0<γ at hγ
  change γ<unitVarianceConversionFactor E at hγk
  change γ≤unitVarianceConversionFactor E/2 at hγk2
  change h<explicitVarianceConversionCutoff e₀ γ at hCut
  have hQ := symmetric_variance_profile_coercivity_with_cutoff e₀ he₀ hd hγ hγk K hAdm hSym hh hh64 hCut hH e he hApex x hx
  have hk : 0<unitVarianceConversionFactor E := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hB : 0≤diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)) := by
    have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
    have hW : 0≤outwardVolumeRatio e₀ := by unfold outwardVolumeRatio; positivity
    unfold diskEnergyError calibratedRadius
    positivity
  have hp : 0≤(min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1) :=
    pow_nonneg (le_min (abs_nonneg _) zero_le_one) _
  have H := profile_budget_sqrt_height_reduce (n:=2) (by norm_num) hk.le hc.le hp hB
    hh.le hhS hγ.le hγk2 (rfl : γ=100*Real.sqrt h) hQ
  ring_nf at H ⊢
  exact H

/-- Explicit direct symmetric profile tolerance test, using only actual
normalized variance deficit, height, and dimension constants. -/
theorem symmetric_variance_profile_small_of_sqrt_height_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*Real.sqrt h <
        unitVarianceConversionFactor E*profileResidualCoercivity e₀*ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := symmetric_variance_profile_coercivity_sqrt_height e₀ he₀ hd K hAdm hSym hh hSmall hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc := mul_nonneg (unitVarianceConversionFactor_pos e₀ he₀ hd).le (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_coercivity_sqrt_height
#print axioms SharpMomentGeometry.symmetric_variance_profile_small_of_sqrt_height_budget
