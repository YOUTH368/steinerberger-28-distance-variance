/- SPDX-License-Identifier: MIT -/
import VarianceSqrtHeightScale
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment

/-- Common finite-scale algebra for reducing a conversion-tolerance
coercivity bound to a direct square-root-height error budget. The
integer one/two distinction is carried by n. -/
theorem profile_budget_sqrt_height_reduce {n k c p D B V h γ:ℝ}
    (hn:0≤n) (hk:0≤k) (hc:0≤c) (hp:0≤p) (hB:0≤B)
    (hh:0≤h) (hhS:h≤Real.sqrt h) (hγ:0≤γ) (hγk:γ≤k/2)
    (hγEq:γ=100*Real.sqrt h)
    (hQ:n*(k-γ)*c*p≤V+n*γ*D+n*(k-γ)*h*B) :
    n*(k/2)*c*p≤V+n*(100*D+k*B)*Real.sqrt h := by
  have hL : n*(k/2)*c*p≤n*(k-γ)*c*p := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show k/2≤k-γ by linarith) hn) hc) hp
    exact H
  have hkγ : 0≤k-γ := by linarith
  have hE : n*(k-γ)*h*B≤n*k*Real.sqrt h*B := by
    have H : (k-γ)*h≤k*Real.sqrt h :=
      mul_le_mul (by linarith) hhS hh hk
    calc
      _ = n*((k-γ)*h)*B := by ring
      _ ≤ n*(k*Real.sqrt h)*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hn) hB
      _ = _ := by ring
  rw [hγEq] at hQ hL hE
  nlinarith only [hL,hQ,hE]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct finite-scale general profile rigidity with all tolerances
removed: at every h below an explicit numerical bound, the truncated
profile error to power d+1 is controlled by normalized variance deficit
plus a completely explicit O(√h) correction. No claim is made that the
exponent or constants are optimal. -/
theorem variance_profile_coercivity_sqrt_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-sharpUnitCoefficient e₀+
      (100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*Real.sqrt h := by
  let γ:=100*Real.sqrt h
  obtain ⟨hγ,hγk2,hγk,hγ1,hh64,hhS,hCut⟩ := variance_sqrt_height_conversion_parameters e₀ he₀ hd hh hSmall
  change 0<γ at hγ
  change γ<unitVarianceConversionFactor E at hγk
  change γ≤unitVarianceConversionFactor E/2 at hγk2
  change h<explicitVarianceConversionCutoff e₀ γ at hCut
  have hQ := variance_profile_coercivity_with_cutoff e₀ he₀ hd hγ hγk K hAdm hh hh64 hCut hH e he hApex x hx
  have hk : 0<unitVarianceConversionFactor E := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hB := (outward_profile_budget_constants_nonneg e₀ hd).2
  have hp : 0≤(min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1) :=
    pow_nonneg (le_min (abs_nonneg _) zero_le_one) _
  have H := profile_budget_sqrt_height_reduce (n:=1) (by norm_num) hk.le hc.le hp hB
    hh.le hhS hγ.le hγk2 (rfl : γ=100*Real.sqrt h) (by simpa only [one_mul] using hQ)
  simpa only [one_mul] using H

/-- Explicit power-budget threshold, with no hidden conversion tolerance.
When the right-hand budget is smaller than k c ε^(d+1)/2, every
point on the actual calibrated disk is ε-close for 0<ε≤1. -/
theorem variance_profile_small_of_sqrt_height_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-sharpUnitCoefficient e₀+
      (100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*Real.sqrt h <
        (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀*ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := variance_profile_coercivity_sqrt_height e₀ he₀ hd K hAdm hh hSmall hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc : 0≤(unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀ :=
    mul_nonneg (by have H := unitVarianceConversionFactor_pos e₀ he₀ hd; positivity)
      (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.profile_budget_sqrt_height_reduce
#print axioms SharpMomentGeometry.variance_profile_coercivity_sqrt_height
#print axioms SharpMomentGeometry.variance_profile_small_of_sqrt_height_budget
