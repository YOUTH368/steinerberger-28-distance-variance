/- SPDX-License-Identifier: MIT -/
import SharpApexDirectionBound
import SharpBoundedApexDirectionUniqueness
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform asymptotic uniqueness of genuine attaining outward axes:
for every ε>0, eventually ALL attaining pairs differ by less than ε√h.
This uses Radial moment saturation to exclude well-separated patches
and the full locally uniform blow-up to exclude intermediate separation.
No uniqueness of an exact finite-height apex or the whole body is claimed. -/
theorem asymptotic_optimal_apex_axes_uniformly_unique
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l, ∀ e f:E, ‖e‖=1 → ‖f‖=1 →
      (1+unitHausdorff (K i))•e∈closure (K i) →
      (1+unitHausdorff (K i))•f∈closure (K i) →
      ‖e-f‖<ε*Real.sqrt (unitHausdorff (K i)) := by
  exact asymptotic_optimal_bounded_apex_axes_uniformly_unique e₀ he₀ hd K hAdm hPos hH hRatio
    (asymptotic_optimal_apex_axis_separation_bound e₀ he₀ hd K hAdm hPos hH hRatio)

/-- Equivalent limit statement for every arbitrary pair of actual
attaining outward axis selections, with no need for a subsequence. -/
theorem asymptotic_optimal_apex_axis_distance_little_o
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e f:ι→E) (he:∀ i,‖e i‖=1) (hf:∀ i,‖f i‖=1)
    (hApexE:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (hApexF:∀ᶠ i in l,(1+unitHausdorff (K i))•f i∈closure (K i)) :
    Tendsto (fun i=>‖e i-f i‖/Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [asymptotic_optimal_apex_axes_uniformly_unique e₀ he₀ hd K hAdm hPos hH hRatio ε hε,
    hPos,hApexE,hApexF] with i hi hp hAe hAf
  have hs := Real.sqrt_pos.mpr hp
  have hh := hi (e i) (f i) (he i) (hf i) hAe hAf
  have hdiv := (div_lt_iff₀ hs).2 hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) hs.le)]
  exact hdiv

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_apex_axes_uniformly_unique
#print axioms SharpMomentGeometry.asymptotic_optimal_apex_axis_distance_little_o
