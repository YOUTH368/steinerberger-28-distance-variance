/- SPDX-License-Identifier: MIT -/
import NearDeepestRayActual
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- No hemisphere choice is needed for the centrally symmetric class:
the transverse norm is sign invariant and a missing direction can always
be reflected to the chosen apex side. -/
theorem symmetric_asymptotic_optimal_near_deepest_ray_radius_unoriented
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (f:ι→E) (hf:∀ᶠ i in l,‖f i‖=1)
    (τ:ι→ℝ) (hτ:Tendsto τ l (𝓝 (dimensionNegativeDepth E)))
    (hMissing:∀ᶠ i in l,(1-τ i*unitHausdorff (K i))•f i∉closure (K i)) :
    Tendsto (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (f i)).2‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let g := fun i=>if 0≤⟪f i,e i⟫_ℝ then f i else -f i
  have hg : ∀ᶠ i in l,‖g i‖=1 := by
    filter_upwards [hf] with i hfi
    unfold g
    split <;> simp [hfi]
  have hDot : ∀ᶠ i in l,0≤⟪g i,e i⟫_ℝ := by
    filter_upwards [] with i
    unfold g
    split
    · assumption
    · rename_i hn
      rw [inner_neg_left]
      linarith only [lt_of_not_ge hn]
  have hMissG : ∀ᶠ i in l,(1-τ i*unitHausdorff (K i))•g i∉closure (K i) := by
    filter_upwards [hMissing,hSym] with i hm hs
    unfold g
    split
    · exact hm
    · intro hmem
      have hS := originSymmetric_closure (K i) hs _ hmem
      rw [smul_neg,neg_neg] at hS
      exact hm hS
  have hEq : (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (g i)).2‖) =
      (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (f i)).2‖) := by
    funext i
    unfold g
    split
    · rfl
    · rw [map_neg,Prod.snd_neg,smul_neg,norm_neg]
  rw [←hEq]
  exact symmetric_asymptotic_optimal_near_deepest_ray_radius e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    g hg hDot τ hτ hMissG

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_near_deepest_ray_radius_unoriented
