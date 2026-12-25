/- SPDX-License-Identifier: MIT -/
import NearDeepestRayTransfer
import NegativeRadialLevelAxisBound
import SymmetricNegativeRadialLevelAxisBound
import SymmetricActualNegativeLevelShape
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual missing rays at any asymptotically deepest threshold are forced
to the calibrated vertex radius in the rescaled transverse coordinates.
The orientations are selected toward the attaining axis. -/
theorem asymptotic_optimal_near_deepest_ray_radius
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (f:ι→E) (hf:∀ᶠ i in l,‖f i‖=1)
    (τ:ι→ℝ) (hτ:Tendsto τ l (𝓝 (dimensionNegativeDepth E)))
    (hMissing:∀ᶠ i in l,(1-τ i*unitHausdorff (K i))•f i∉closure (K i)) :
    Tendsto (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (f i)).2‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let D := dimensionNegativeDepth E
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hτlo := hτ.eventually (Ioi_mem_nhds (show D/2<D by linarith))
  have hτhi := hτ.eventually (Iio_mem_nhds hD1)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hMissingHalf : ∀ᶠ i in l,(1-(D/2)*unitHausdorff (K i))•f i∉closure (K i) := by
    filter_upwards [hAdm,hPos,hSmall,hτlo,hτhi,hMissing] with i ha hp hs hlo hhi hm
    obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
    have hzero : (0:E)∈closure (K i) := hi (by rw [mem_closedBall,dist_self]; linarith)
    intro hmem
    exact hm (inward_ray_mono _ hcv hzero hp (by linarith) hlo.le hhi.le _ hmem)
  have hLoc := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex (D/2)
    (by positivity) (by linarith)
  have hChord : ∀ᶠ i in l,‖e i-f i‖≤10*Real.sqrt (unitHausdorff (K i)) := by
    filter_upwards [hLoc,hMissingHalf,hf] with i hL hm hfi
    exact hL (f i) hfi hm
  have hSQ : Tendsto (fun i=>Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>10*Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by simpa [mul_comm] using hSQ.mul_const (10:ℝ)
  have hChSmall := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hDot : ∀ᶠ i in l,0≤⟪f i,e i⟫_ℝ := by
    filter_upwards [hChord,hChSmall,hf] with i hc hs hfi
    exact oriented_of_short_unit_chord (he i) hfi (hc.trans_lt hs)
  refine near_deepest_ray_of_localized_profile hd K hAdm hPos hH e he f hf hDot τ hτ hMissing ?_ ?_
  · filter_upwards [hPos,hChord] with i hp hc
    exact negative_proj_norm_le_chord (e i) (f i) (he i) hp hc
  · intro δ hδ
    have hPr := asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hPr] with i hi
    intro x hx
    exact (hi x hx).2

/-- Same localization at an asymptotically deepest missing direction of
the centrally symmetric class, after choosing its sign toward the
attaining axis. -/
theorem symmetric_asymptotic_optimal_near_deepest_ray_radius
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
    (hDot:∀ᶠ i in l,0≤⟪f i,e i⟫_ℝ)
    (τ:ι→ℝ) (hτ:Tendsto τ l (𝓝 (dimensionNegativeDepth E)))
    (hMissing:∀ᶠ i in l,(1-τ i*unitHausdorff (K i))•f i∉closure (K i)) :
    Tendsto (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (f i)).2‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let D := dimensionNegativeDepth E
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hτlo := hτ.eventually (Ioi_mem_nhds (show D/2<D by linarith))
  have hτhi := hτ.eventually (Iio_mem_nhds hD1)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hMissingHalf : ∀ᶠ i in l,(1-(D/2)*unitHausdorff (K i))•f i∉closure (K i) := by
    filter_upwards [hAdm,hPos,hSmall,hτlo,hτhi,hMissing] with i ha hp hs hlo hhi hm
    obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
    have hzero : (0:E)∈closure (K i) := hi (by rw [mem_closedBall,dist_self]; linarith)
    intro hmem
    exact hm (inward_ray_mono _ hcv hzero hp (by linarith) hlo.le hhi.le _ hmem)
  have hLoc := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex (D/2)
    (by positivity) (by linarith)
  refine near_deepest_ray_of_localized_profile hd K hAdm hPos hH e he f hf hDot τ hτ hMissing ?_ ?_
  · filter_upwards [hPos,hLoc,hMissingHalf,hf,hDot] with i hp hL hm hfi hdi
    have hc := hL (f i) hfi hm
    rw [projective_chord_eq_oriented (e i) (f i) (he i) hfi hdi] at hc
    exact negative_proj_norm_le_chord (e i) (f i) (he i) hp hc
  · intro δ hδ
    have hPr := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hPr] with i hi
    intro x hx
    exact (hi x hx).2

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_near_deepest_ray_radius
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_near_deepest_ray_radius
