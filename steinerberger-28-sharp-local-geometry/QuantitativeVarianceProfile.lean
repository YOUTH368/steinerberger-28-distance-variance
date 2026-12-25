/- SPDX-License-Identifier: MIT -/
import QuantitativeProfileResidual
import SharpVarianceResidualUniform
import NegativeRadialUnitAnnulus
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine finite-scale uniform variance gap coercivity inequality,
valid at every sufficiently small h for each fixed conversion tolerance
γ. It quantifies the pointwise calibrated profile discrepancy to the
power d+1. The small-h cutoff still depends on γ, through the previously
proved variance conversion estimate. -/
theorem uniform_variance_profile_coercivity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,∀ K:Set E,unitAdmissible K→unitHausdorff K=h→
      ∀ e:E,∀ he:‖e‖=1,(1+h)•e∈closure K→
        ∀ x:((ℝ∙e)ᗮ),x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))→
          (unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
            (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)
          ≤ unitVarianceRatio K-sharpUnitCoefficient e₀+
            γ*outwardSharpMomentCoefficient e₀+
            (unitVarianceConversionFactor E-γ)*h*outwardMomentErrorCoefficient e₀ := by
  let k := unitVarianceConversionFactor E
  let D := outwardSharpMomentCoefficient e₀
  let B := outwardMomentErrorCoefficient e₀
  have hCoef : sharpUnitCoefficient e₀=k*D := rfl
  have hV := uniform_outward_variance_residual_lower e₀ he₀ hd hγ hγk.le
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h:ℝ in 𝓝[>] 0,h<1/64 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/64)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hV,hp,hsmall] with h hv hh hsmall'
  intro K hAdm hH e he hApex x hx
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  have hR := axisTopResidual_quantitative_truncated (closure K) hc hcv hd e he hh hsmall'.le hi ho hApex x hx
  rw [profileResidualCoercivity_direction_independent e e₀ he he₀] at hR
  have hVr := hv K hAdm hH e he hApex
  change (k-γ)*(D-h*B+axisTopResidual (closure K) e he h)≤unitVarianceRatio K at hVr
  change (k-γ)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-sharpUnitCoefficient e₀+γ*D+(k-γ)*h*B
  rw [hCoef]
  have hRq := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hγk.le)
  nlinarith only [hVr,hRq]

/-- Explicit Hölder-modulus threshold: for any fixed conversion tolerance
γ, variance deficit and the O(h) geometric error control every point
of the actual calibrated disk at the documented d+1 power scale.
In this theorem the left-hand tolerance ε can vary independently of h
and the body, subject only to 0<ε≤1. -/
theorem uniform_variance_profile_small_of_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {γ:ℝ} (hγ:0<γ) (hγk:γ<unitVarianceConversionFactor E) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,∀ K:Set E,unitAdmissible K→unitHausdorff K=h→
      ∀ e:E,∀ he:‖e‖=1,(1+h)•e∈closure K→
        ∀ ε:ℝ,0<ε→ε≤1→
          unitVarianceRatio K-sharpUnitCoefficient e₀+
            γ*outwardSharpMomentCoefficient e₀+
            (unitVarianceConversionFactor E-γ)*h*outwardMomentErrorCoefficient e₀
            < (unitVarianceConversionFactor E-γ)*profileResidualCoercivity e₀*
              ε^(Module.finrank ℝ E+1) →
          ∀ x:((ℝ∙e)ᗮ),x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))→
            |axisTopDeviation (closure K) e he h x|<ε := by
  have hQ := uniform_variance_profile_coercivity e₀ he₀ hd hγ hγk
  filter_upwards [hQ] with h hq
  intro K hAdm hH e he hApex ε hε hε1 hbud x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc := mul_nonneg (sub_nonneg.mpr hγk.le) (profileResidualCoercivity_pos e₀ hd).le
  have H := mul_le_mul_of_nonneg_left hp hc
  exact (not_lt_of_ge ((H.trans (hq K hAdm hH e he hApex x hx)))) hbud

end SharpMomentGeometry
#print axioms SharpMomentGeometry.uniform_variance_profile_coercivity
#print axioms SharpMomentGeometry.uniform_variance_profile_small_of_budget
