/- SPDX-License-Identifier: MIT -/
import SymmetricNearApexDirections
import PositiveRadialLevelAmbientMoment
import SharpApexMomentLocalization
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every true point with at least any given positive proportion of the maximal radial height
eventually lies near one of the opposite outward apex directions.
The natural angular distance here is projective (unoriented axes). -/
theorem symmetric_asymptotic_optimal_positive_radial_projective_bound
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
    ∀ᶠ i in l, ∀ f:E, ∀ r:ℝ, ‖f‖=1 → (1+τ*unitHausdorff (K i)≤r) →
      r•f∈closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖≤8*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let N := positiveRadialLevelMomentCoefficient e₀ τ
  have hN : 0<N := positive_radial_level_coefficient_pos e₀ hτ
  obtain ⟨_,_,hRem⟩ := symmetric_asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hRemSmall := hRem.eventually (Iio_mem_nhds hN)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  filter_upwards [hAdm,hPos,hSmall,hRemSmall] with i ha hp hs hrem
  intro f r hf hr hap
  by_contra! hn
  have hsE : 8*Real.sqrt (H i)<‖e i-f‖ := hn.trans_le (min_le_left _ _)
  have hsN : 8*Real.sqrt (H i)<‖(-e i)-f‖ := hn.trans_le (min_le_right _ _)
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hnC : C.Nonempty := ⟨_,hap⟩
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hnC hp
  dsimp only at hGeo
  have hLow := actual_positive_radial_level_patch_moment_lower C hcC hcv.closure f hf hp hs.le hτ hτ1 hr hGeo.1 hGeo.2.1 hap
  rw [positive_radial_level_coefficient_direction_independent f e₀ hf he₀ τ] at hLow
  have hBudget := third_patch_moment_le_symmetric_remainder C hcC (e i) f hp hsE hsN
  exact (not_le_of_gt hrem) (hLow.trans hBudget)

/-- The same positive radial threshold estimate for unrestricted optimal
convex bodies. There is one attaining axis, rather than the unoriented
antipodal axis. -/
theorem asymptotic_optimal_positive_radial_axis_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (τ:ℝ) (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l, ∀ f:E, ∀ r:ℝ, ‖f‖=1 → (1+τ*unitHausdorff (K i)≤r) →
      r•f∈closure (K i) →
      ‖e i-f‖≤8*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let N := positiveRadialLevelMomentCoefficient e₀ τ
  have hN : 0<N := positive_radial_level_coefficient_pos e₀ hτ
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  obtain ⟨hPatch,_⟩ := asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hLarge := hPatch.eventually (Ioi_mem_nhds (show D-N/4<D by linarith))
  have hLow := hMom.eventually (Iio_mem_nhds (show D<D+N/4 by linarith))
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  filter_upwards [hAdm,hPos,hSmall,hLarge,hLow] with i ha hp hs hlarge hlow
  intro f r hf hr hap
  by_contra! hn
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hnC : C.Nonempty := ⟨_,hap⟩
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hnC hp
  dsimp only at hGeo
  have hF := actual_positive_radial_level_patch_moment_lower C hcC hcv.closure f hf hp hs.le hτ hτ1 hr hGeo.1 hGeo.2.1 hap
  rw [positive_radial_level_coefficient_direction_independent f e₀ hf he₀ τ] at hF
  have hBudget := local_patch_pair_budget C hcC hVC (e i) f hp hn
  rw [hLaw] at hBudget
  change localAmbientPatchMoment C (e i) (H i)+localAmbientPatchMoment C f (H i)≤unitMomentRatio (K i) at hBudget
  linarith only [hF,hBudget,hlarge,hlow,hN]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_positive_radial_axis_bound
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_positive_radial_projective_bound
