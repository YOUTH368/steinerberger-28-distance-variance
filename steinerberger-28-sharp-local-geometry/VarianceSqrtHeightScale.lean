/- SPDX-License-Identifier: MIT -/
import VarianceCutoffQuadratic
import ExplicitQuantitativeVarianceProfile
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit height bound permitting the conversion loss 100√h.
It ensures the loss is at most both one and half the sharp factor. -/
def varianceSqrtHeightCutoff (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (min 1 (unitVarianceConversionFactor E/2))^2/10000

theorem varianceSqrtHeightCutoff_pos (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    0<varianceSqrtHeightCutoff E := by
  unfold varianceSqrtHeightCutoff
  have hk := unitVarianceConversionFactor_pos e he hd
  have hm : 0<min 1 (unitVarianceConversionFactor E/2) := lt_min zero_lt_one (by positivity)
  positivity

/-- For every admissibly small positive h, the explicit choice
γ=100√h lies in the valid conversion range and h is strictly below
the explicit cutoff δ_var(γ). -/
theorem variance_sqrt_height_conversion_parameters (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) {h:ℝ} (hh:0<h)
    (hSmall:h≤varianceSqrtHeightCutoff E) :
    let γ:=100*Real.sqrt h
    0<γ ∧ γ≤unitVarianceConversionFactor E/2 ∧ γ<unitVarianceConversionFactor E ∧
      γ≤1 ∧ h≤1/64 ∧ h≤Real.sqrt h ∧ h<explicitVarianceConversionCutoff e γ := by
  dsimp only
  let k := unitVarianceConversionFactor E
  let u := min 1 (k/2)
  let γ := 100*Real.sqrt h
  have hk : 0<k := unitVarianceConversionFactor_pos e he hd
  have hu : 0<u := lt_min zero_lt_one (by positivity)
  have hu1 : u≤1 := min_le_left _ _
  have hγ : 0<γ := by unfold γ; positivity
  have hγsq : γ^2=10000*h := by
    unfold γ
    rw [mul_pow,Real.sq_sqrt hh.le]
    norm_num
  have hScale : h≤u^2/10000 := hSmall
  have hγu : γ≤u := by
    apply (sq_le_sq₀ hγ.le hu.le).1
    rw [hγsq]
    linarith only [hScale]
  have hγk2 : γ≤k/2 := hγu.trans (min_le_right _ _)
  have hγk : γ<k := hγk2.trans_lt (by linarith)
  have hγ1 : γ≤1 := hγu.trans hu1
  have hUsq := (sq_le_sq₀ hu.le zero_le_one).2 hu1
  have hh64 : h≤1/64 := by nlinarith only [hScale,hUsq]
  have hh1 : h≤1 := hh64.trans (by norm_num)
  have hhS : h≤Real.sqrt h := by
    apply (sq_le_sq₀ hh.le (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hh.le]
    nlinarith only [mul_le_mul_of_nonneg_right hh1 hh.le]
  have hCut : h<explicitVarianceConversionCutoff e γ := by
    calc
      h<γ^2/9216 := by rw [hγsq]; nlinarith only [hh]
      _≤_ := explicitVarianceConversionCutoff_ge_quadratic e he hγ hγ1
  exact ⟨hγ,hγk2,hγk,hγ1,hh64,hhS,hCut⟩

/-- All dimensional constants in the general quantitative budget are
nonnegative. -/
theorem outward_profile_budget_constants_nonneg (e:E) (hd:2≤Module.finrank ℝ E) :
    0≤outwardSharpMomentCoefficient e ∧ 0≤outwardMomentErrorCoefficient e := by
  have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hW : 0≤outwardVolumeRatio e := by unfold outwardVolumeRatio; positivity
  constructor
  · unfold outwardSharpMomentCoefficient calibratedRadius
    positivity
  · unfold outwardMomentErrorCoefficient calibratedRadius
    positivity

end SharpMomentGeometry
#print axioms SharpMomentGeometry.varianceSqrtHeightCutoff_pos
#print axioms SharpMomentGeometry.variance_sqrt_height_conversion_parameters
#print axioms SharpMomentGeometry.outward_profile_budget_constants_nonneg
