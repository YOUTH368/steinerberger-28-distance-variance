/- SPDX-License-Identifier: MIT -/
import ProjectedHemisphereHomeomorph
import NegativeRadialLevelAxisBound
import SymmetricNegativeRadialLevelAxisBound
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine localized projected negative sets are eventually open in all
transverse coordinates, because a fixed-radius localization escapes
the equatorial boundary at small Hausdorff height. -/
theorem projectedNegativeRadialSet_eventually_open_of_bound
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1) (τ:ℝ)
    (hBound:∀ᶠ i in l,∀ y∈projectedNegativeRadialSet (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) τ, ‖y‖≤10) :
    ∀ᶠ i in l,IsOpen (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ) := by
  have hSmall := hH.eventually (Iio_mem_nhds (show 0<(1:ℝ)/100 by norm_num))
  filter_upwards [hPos,hSmall,hBound] with i hp hs hb
  apply isOpen_projectedNegativeRadialSet_of_inside isClosed_closure (e i) (he i) hp
  intro y hy
  have hN := hb y hy
  have hq : ‖y‖^2≤100 := by nlinarith [norm_nonneg y]
  change unitHausdorff (K i)<1/100 at hs
  exact (mul_le_mul_of_nonneg_left hq hp.le).trans_lt (by linarith)

theorem asymptotic_optimal_projected_negative_radial_open
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l,IsOpen (projectedNegativeRadialSet (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) τ) := by
  have hB := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  apply projectedNegativeRadialSet_eventually_open_of_bound K hPos hH e he τ
  filter_upwards [hB,hPos] with i hb hp
  rintro y ⟨f,hf,_,hm,rfl⟩
  exact negative_proj_norm_le_chord (e i) f (he i) hp (hb f hf hm)

theorem symmetric_asymptotic_optimal_projected_negative_radial_open
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ:ℝ} (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l,IsOpen (projectedNegativeRadialSet (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) τ) := by
  have hB := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  apply projectedNegativeRadialSet_eventually_open_of_bound K hPos hH e he τ
  filter_upwards [hB,hPos] with i hb hp
  rintro y ⟨f,hf,hdot,hm,rfl⟩
  have H := hb f hf hm
  rw [projective_chord_eq_oriented (e i) f (he i) hf hdot] at H
  exact negative_proj_norm_le_chord (e i) f (he i) hp H

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projectedNegativeRadialSet_eventually_open_of_bound
#print axioms SharpMomentGeometry.asymptotic_optimal_projected_negative_radial_open
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_projected_negative_radial_open
