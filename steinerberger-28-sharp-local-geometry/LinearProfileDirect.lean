/- SPDX-License-Identifier: MIT -/
import VarianceCutoffLinear
import LinearProfileCoercivity
import VarianceSqrtHeightScale
import ExplicitProfileRootModulus

set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Explicit height bound permitting the conversion loss 128h.
It ensures the loss is at most both one and half the sharp factor. -/
def varianceLinearHeightCutoff (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  min 1 (unitVarianceConversionFactor E/2)/128

theorem varianceLinearHeightCutoff_pos (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    0<varianceLinearHeightCutoff E := by
  unfold varianceLinearHeightCutoff
  have hk := unitVarianceConversionFactor_pos e he hd
  have hm : 0<min 1 (unitVarianceConversionFactor E/2) := lt_min zero_lt_one (by positivity)
  positivity

/-- For every admissibly small positive h, the explicit choice
γ=128h lies in the valid conversion range and h is strictly below
the explicit cutoff δ_var(γ). -/
theorem variance_linear_height_conversion_parameters (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) {h:ℝ} (hh:0<h)
    (hSmall:h≤varianceLinearHeightCutoff E) :
    let γ:=128*h
    0<γ ∧ γ≤unitVarianceConversionFactor E/2 ∧ γ<unitVarianceConversionFactor E ∧
      γ≤1 ∧ h≤1/64 ∧ h<linearVarianceConversionCutoff e γ := by
  dsimp only
  let k := unitVarianceConversionFactor E
  let u := min 1 (k/2)
  let γ := 128*h
  have hk : 0<k := unitVarianceConversionFactor_pos e he hd
  have hu : 0<u := lt_min zero_lt_one (by positivity)
  have hu1 : u≤1 := min_le_left _ _
  have hγ : 0<γ := by unfold γ; positivity
  have hScale : h≤u/128 := hSmall
  have hγu : γ≤u := by unfold γ; linarith only [hScale]
  have hγk2 : γ≤k/2 := hγu.trans (min_le_right _ _)
  have hγk : γ<k := hγk2.trans_lt (by linarith)
  have hγ1 : γ≤1 := hγu.trans hu1
  have hh64 : h≤1/64 := by linarith only [hScale,hu1]
  have hCut : h<linearVarianceConversionCutoff e γ := by
    calc
      h<γ/108 := by unfold γ; linarith only [hh]
      _≤_ := linearVarianceConversionCutoff_ge_linear e he hγ hγ1
  exact ⟨hγ,hγk2,hγk,hγ1,hh64,hCut⟩


end SharpMomentGeometry
#print axioms SharpMomentGeometry.varianceLinearHeightCutoff_pos
#print axioms SharpMomentGeometry.variance_linear_height_conversion_parameters

set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment

/-- Common finite-scale algebra for reducing a conversion-tolerance
coercivity bound to a direct linear-height error budget. The
integer one/two distinction is carried by n. -/
theorem profile_budget_linear_height_reduce {n k c p D B V h γ:ℝ}
    (hn:0≤n) (hk:0≤k) (hc:0≤c) (hp:0≤p) (hB:0≤B)
    (hh:0≤h) (hγ:0≤γ) (hγk:γ≤k/2)
    (hγEq:γ=128*h)
    (hQ:n*(k-γ)*c*p≤V+n*γ*D+n*(k-γ)*h*B) :
    n*(k/2)*c*p≤V+n*(128*D+k*B)*h := by
  have hL : n*(k/2)*c*p≤n*(k-γ)*c*p := by
    have H := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show k/2≤k-γ by linarith) hn) hc) hp
    exact H
  have hkγ : 0≤k-γ := by linarith
  have hE : n*(k-γ)*h*B≤n*k*h*B := by
    have H : (k-γ)*h≤k*h :=
      mul_le_mul (by linarith) le_rfl hh hk
    calc
      _ = n*((k-γ)*h)*B := by ring
      _ ≤ n*(k*h)*B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hn) hB
      _ = _ := by ring
  rw [hγEq] at hQ hL hE
  nlinarith only [hL,hQ,hE]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct finite-scale general profile rigidity with all tolerances
removed: at every h below an explicit numerical bound, the truncated
profile error to power d+1 is controlled by normalized variance deficit
plus a completely explicit O(h) correction. No claim is made that the
exponent or constants are optimal. -/
theorem variance_profile_coercivity_linear_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-sharpUnitCoefficient e₀+
      (128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*h := by
  let γ:=128*h
  obtain ⟨hγ,hγk2,hγk,hγ1,hh64,hCut⟩ := variance_linear_height_conversion_parameters e₀ he₀ hd hh hSmall
  change 0<γ at hγ
  change γ<unitVarianceConversionFactor E at hγk
  change γ≤unitVarianceConversionFactor E/2 at hγk2
  change h<linearVarianceConversionCutoff e₀ γ at hCut
  have hQ := variance_profile_coercivity_linear_cutoff e₀ he₀ hd hγ hγk K hAdm hh hh64 hCut hH e he hApex x hx
  have hk : 0<unitVarianceConversionFactor E := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hB := (outward_profile_budget_constants_nonneg e₀ hd).2
  have hp : 0≤(min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1) :=
    pow_nonneg (le_min (abs_nonneg _) zero_le_one) _
  have H := profile_budget_linear_height_reduce (n:=1) (by norm_num) hk.le hc.le hp hB
    hh.le hγ.le hγk2 (rfl : γ=128*h) (by simpa only [one_mul] using hQ)
  simpa only [one_mul] using H

/-- Explicit power-budget threshold, with no hidden conversion tolerance.
When the right-hand budget is smaller than k c ε^(d+1)/2, every
point on the actual calibrated disk is ε-close for 0<ε≤1. -/
theorem variance_profile_small_of_linear_height_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-sharpUnitCoefficient e₀+
      (128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*h <
        (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀*ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := variance_profile_coercivity_linear_height e₀ he₀ hd K hAdm hh hSmall hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc : 0≤(unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀ :=
    mul_nonneg (by have H := unitVarianceConversionFactor_pos e₀ he₀ hd; positivity)
      (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.profile_budget_linear_height_reduce
#print axioms SharpMomentGeometry.variance_profile_coercivity_linear_height
#print axioms SharpMomentGeometry.variance_profile_small_of_linear_height_budget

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
favor of the explicit O(h) correction. The statement applies at
any chosen genuine attaining tip in the centrally symmetric class. -/
theorem symmetric_variance_profile_coercivity_linear_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    unitVarianceConversionFactor E*profileResidualCoercivity e₀*
      (min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1)≤
      unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*h := by
  let γ:=128*h
  obtain ⟨hγ,hγk2,hγk,hγ1,hh64,hCut⟩ := variance_linear_height_conversion_parameters e₀ he₀ hd hh hSmall
  change 0<γ at hγ
  change γ<unitVarianceConversionFactor E at hγk
  change γ≤unitVarianceConversionFactor E/2 at hγk2
  change h<linearVarianceConversionCutoff e₀ γ at hCut
  have hQ := symmetric_variance_profile_coercivity_linear_cutoff e₀ he₀ hd hγ hγk K hAdm hSym hh hh64 hCut hH e he hApex x hx
  have hk : 0<unitVarianceConversionFactor E := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hB : 0≤diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)) := by
    have hd0 : (0:ℝ)<Module.finrank ℝ E := by exact_mod_cast (show 0<Module.finrank ℝ E by omega)
    have hW : 0≤outwardVolumeRatio e₀ := by unfold outwardVolumeRatio; positivity
    unfold diskEnergyError calibratedRadius
    positivity
  have hp : 0≤(min |axisTopDeviation (closure K) e he h x| 1)^(Module.finrank ℝ E+1) :=
    pow_nonneg (le_min (abs_nonneg _) zero_le_one) _
  have H := profile_budget_linear_height_reduce (n:=2) (by norm_num) hk.le hc.le hp hB
    hh.le hγ.le hγk2 (rfl : γ=128*h) hQ
  ring_nf at H ⊢
  exact H

/-- Explicit direct symmetric profile tolerance test, using only actual
normalized variance deficit, height, and dimension constants. -/
theorem symmetric_variance_profile_small_of_linear_height_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    {ε:ℝ} (hε:0<ε) (hε1:ε≤1)
    (hbud:unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*h <
        unitVarianceConversionFactor E*profileResidualCoercivity e₀*ε^(Module.finrank ℝ E+1))
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    |axisTopDeviation (closure K) e he h x|<ε := by
  have hq := symmetric_variance_profile_coercivity_linear_height e₀ he₀ hd K hAdm hSym hh hSmall hH e he hApex x hx
  by_contra! hlarge
  have ht : ε≤min |axisTopDeviation (closure K) e he h x| 1 := le_min hlarge hε1
  have hp := pow_le_pow_left₀ hε.le ht (Module.finrank ℝ E+1)
  have hc := mul_nonneg (unitVarianceConversionFactor_pos e₀ he₀ hd).le (profileResidualCoercivity_pos e₀ hd).le
  exact (not_le_of_gt hbud) ((mul_le_mul_of_nonneg_left hp hc).trans hq)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_coercivity_linear_height
#print axioms SharpMomentGeometry.symmetric_variance_profile_small_of_linear_height_budget

set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-dependent explicit Hölder bound on the actual profile
deviation at each calibrated-disk point. If its explicit budget is
less than the displayed coefficient, the true untruncated deviation
is bounded by the same root. -/
theorem variance_profile_root_modulus_linear_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    let A := (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀
    let B := unitVarianceRatio K-sharpUnitCoefficient e₀+
      (128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*h
    let p := ((Module.finrank ℝ E+1:ℕ):ℝ)⁻¹
    0≤B ∧ min |axisTopDeviation (closure K) e he h x| 1≤(B/A)^p ∧
      (B<A→|axisTopDeviation (closure K) e he h x|≤(B/A)^p) := by
  dsimp only
  have hk := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hQ := variance_profile_coercivity_linear_height e₀ he₀ hd K hAdm hh hSmall hH e he hApex x hx
  exact truncated_profile_power_implies_root (abs_nonneg _) (mul_pos (by positivity) hc) (by omega) hQ

end SharpMomentGeometry
#print axioms SharpMomentGeometry.variance_profile_root_modulus_linear_height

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
theorem symmetric_variance_profile_root_modulus_linear_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceLinearHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    let A := unitVarianceConversionFactor E*profileResidualCoercivity e₀
    let B := unitVarianceRatio K-2*sharpUnitCoefficient e₀+
      2*(128*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))*h
    let p := ((Module.finrank ℝ E+1:ℕ):ℝ)⁻¹
    0≤B ∧ min |axisTopDeviation (closure K) e he h x| 1≤(B/A)^p ∧
      (B<A→|axisTopDeviation (closure K) e he h x|≤(B/A)^p) := by
  dsimp only
  have hk := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hQ := symmetric_variance_profile_coercivity_linear_height e₀ he₀ hd K hAdm hSym hh hSmall hH e he hApex x hx
  exact truncated_profile_power_implies_root (abs_nonneg _) (mul_pos hk hc) (by omega) hQ

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_variance_profile_root_modulus_linear_height
