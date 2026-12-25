/- SPDX-License-Identifier: MIT -/
import SymmetricNegativeRadialLevelAxisBound
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Outside the shrinking attaining-axis patch, both the outward and
inward radial deviations are smaller than any prescribed fixed proportion
of the Hausdorff height, eventually. This concerns actual points of the
body closure rather than an abstract radial profile. -/
theorem asymptotic_optimal_signed_radial_localization
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (τ:ℝ) (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l, ∀ f:E, ‖f‖=1 →
      10*Real.sqrt (unitHausdorff (K i)) < ‖e i-f‖ →
      (1-τ*unitHausdorff (K i))•f∈closure (K i) ∧
      (1+τ*unitHausdorff (K i))•f∉closure (K i) := by
  have hn := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hp := asymptotic_optimal_positive_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  filter_upwards [hn,hp] with i hiN hiP
  intro f hf hfar
  constructor
  · by_contra hmiss
    exact (not_le_of_gt hfar) (hiN f hf hmiss)
  · intro hhit
    have hnear := hiP f (1+τ*unitHausdorff (K i)) hf le_rfl hhit
    have hrad : 8*Real.sqrt (unitHausdorff (K i))≤10*Real.sqrt (unitHausdorff (K i)) := by
      linarith [Real.sqrt_nonneg (unitHausdorff (K i))]
    exact (not_le_of_gt hfar) (hnear.trans hrad)

/-- Two-patch version of full signed radial localization for centrally
symmetric asymptotically optimal convex bodies. -/
theorem symmetric_asymptotic_optimal_signed_radial_localization
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (τ:ℝ) (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l, ∀ f:E, ‖f‖=1 →
      10*Real.sqrt (unitHausdorff (K i)) < min ‖e i-f‖ ‖(-e i)-f‖ →
      (1-τ*unitHausdorff (K i))•f∈closure (K i) ∧
      (1+τ*unitHausdorff (K i))•f∉closure (K i) := by
  have hn := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hp := symmetric_asymptotic_optimal_positive_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  filter_upwards [hn,hp] with i hiN hiP
  intro f hf hfar
  constructor
  · by_contra hmiss
    exact (not_le_of_gt hfar) (hiN f hf hmiss)
  · intro hhit
    have hnear := hiP f (1+τ*unitHausdorff (K i)) hf le_rfl hhit
    have hrad : 8*Real.sqrt (unitHausdorff (K i))≤10*Real.sqrt (unitHausdorff (K i)) := by
      linarith [Real.sqrt_nonneg (unitHausdorff (K i))]
    exact (not_le_of_gt hfar) (hnear.trans hrad)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_signed_radial_localization
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_signed_radial_localization
