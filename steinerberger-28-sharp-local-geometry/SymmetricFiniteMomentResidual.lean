/- SPDX-License-Identifier: MIT -/
import ExplicitQuantitativeVarianceProfile
import SymmetricAmbientDiskEnergy
import SymmetricInwardCapBudget
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact finite-scale half-budget residual inequality in the symmetric
class. It quantifies the remaining calibrated residual independently of
the variance conversion tolerance. -/
theorem symmetric_unit_moment_profile_residual_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K) (hSym:originSymmetric K)
    {h:ℝ} (hh:0<h) (hsmall:h≤1/64) (hH:unitHausdorff K=h)
    (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K) :
    2*(outwardSharpMomentCoefficient e₀+
      axisTopResidual (closure K) e he h-
      h*diskEnergyError e₀ (calibratedRadius (Module.finrank ℝ E:ℝ)))≤unitMomentRatio K := by
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd' : 2≤d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd0
  have hT4 : T^2≤4 := by
    rw [hT2]
    apply (div_le_iff₀ hd0).2
    linarith
  have hH4 := mul_le_mul_of_nonneg_left hT4 hh.le
  have hsafe : h*T^2<(1-h)^2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤63/64)
      (show (63:ℝ)/64≤1-h by linarith) 2
    nlinarith only [hH4,hpow,hsmall]
  have herr : h*(1+2*T^2)≤1/2 := by
    nlinarith only [hH4,hsmall]
  have hh1 : h≤1/2 := by linarith
  have hPos : 0<unitHausdorff K := hH.symm ▸ hh
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus K hAdm hPos
  rw [hH] at hi ho
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hAdm.1
  have hV : (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) (closure K) := hAdm.2.1.trans hVol.symm
  have hBig := actual_symmetric_axis_disk_energy_upper (closure K) hc hcv hd
    (originSymmetric_closure K hSym) hV e he hh hh1 hT hsafe herr hi ho hApex
  have hInner := actual_axis_calibrated_disk_energy_lower (closure K) hc hcv hd e he hh hh1 hsafe hi ho hApex
  have hErr : diskEnergyError e T=diskEnergyError e₀ T := by
    unfold diskEnergyError outwardVolumeRatio
    rw [transverse_volume_independent e e₀ he he₀]
  rw [hErr,hLaw] at hBig
  rw [outward_coefficient_direction_independent e e₀ he he₀] at hInner
  have hBig' : 2*(axisTopDiskEnergy (closure K) e he h T-h*diskEnergyError e₀ T)≤unitMomentRatio K := by
    unfold unitMomentRatio
    rw [hH]
    exact hBig
  change 2*(outwardSharpMomentCoefficient e₀+axisTopResidual (closure K) e he h-
    h*diskEnergyError e₀ T)≤unitMomentRatio K
  linarith only [hInner,hBig']


end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_unit_moment_profile_residual_bound
