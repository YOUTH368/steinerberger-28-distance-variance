/- SPDX-License-Identifier: MIT -/
import SolidAngleVolumeLimitTransfer
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact leading solid-angle volume limit in the unrestricted sharp
class at every fixed strictly interior negative level. Normalization
divides the true ambient unit-ball sector volume by the transverse
unit-ball volume and (sqrt h)^(d-1), not by a projected surrogate. -/
theorem asymptotic_optimal_actual_solid_angle_volume_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>normalizedNegativeRayConeVolume (closure (K i)) (e i)
      (unitHausdorff (K i)) τ) l
      (𝓝 ((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ))) := by
  dsimp only
  let d := Module.finrank ℝ E
  let T := calibratedRadius (d:ℝ)
  have hd0 : (0:ℝ)<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hD := calibratedNegativeDepth_dimension hd0
  have hτD' : τ<calibratedNegativeDepth T := by rw [hD]; exact hτD
  have hm : ((d-1:ℕ):ℝ)+1=(d:ℝ) := by
    exact_mod_cast (show d-1+1=d by unfold d; omega)
  have hEq : coneLeadingCoefficient (d-1) T τ =
      (calibratedNegativeOuterRadius T τ^(d-1)-calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ) := by
    unfold coneLeadingCoefficient
    rw [hm]
  rw [←hEq]
  apply normalizedNegativeRayConeVolume_tendsto_of_sandwich hd K hPos hH e he hτ hτD'
  intro η hη hηlo hηhi
  have hhi : τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) := by
    rw [hD] at hηhi
    exact hηhi
  exact asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
    hτ hη hηlo hhi

/-- Same sharp volume law on the positively oriented hemisphere of the
centrally symmetric sharp class. The normalization is the identical
one-sector normalization, not the sum of the two antipodal sectors. -/
theorem symmetric_asymptotic_optimal_actual_solid_angle_volume_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let d := Module.finrank ℝ E
    let T := calibratedRadius (d:ℝ)
    Tendsto (fun i=>normalizedNegativeRayConeVolume (closure (K i)) (e i)
      (unitHausdorff (K i)) τ) l
      (𝓝 ((calibratedNegativeOuterRadius T τ^(d-1)-
        calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ))) := by
  dsimp only
  let d := Module.finrank ℝ E
  let T := calibratedRadius (d:ℝ)
  have hd0 : (0:ℝ)<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hD := calibratedNegativeDepth_dimension hd0
  have hτD' : τ<calibratedNegativeDepth T := by rw [hD]; exact hτD
  have hm : ((d-1:ℕ):ℝ)+1=(d:ℝ) := by
    exact_mod_cast (show d-1+1=d by unfold d; omega)
  have hEq : coneLeadingCoefficient (d-1) T τ =
      (calibratedNegativeOuterRadius T τ^(d-1)-calibratedNegativeInnerRadius T τ^(d-1))/(d:ℝ) := by
    unfold coneLeadingCoefficient
    rw [hm]
  rw [←hEq]
  apply normalizedNegativeRayConeVolume_tendsto_of_sandwich hd K hPos hH e he hτ hτD'
  intro η hη hηlo hηhi
  have hhi : τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)) := by
    rw [hD] at hηhi
    exact hηhi
  exact symmetric_asymptotic_optimal_projected_negative_exact_annular_sandwich e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    hτ hη hηlo hhi

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_actual_solid_angle_volume_limit
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_actual_solid_angle_volume_limit
