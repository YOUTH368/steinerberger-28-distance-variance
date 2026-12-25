/- SPDX-License-Identifier: MIT -/
import PositiveRadialLevelAxisBound
import InwardRadialSeparation
import InwardScaledCapUniform
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every radial direction with deficiency at least a fixed positive
fraction of the exact Hausdorff height lies within 10√h of an attaining
outward direction, for asymptotically sharp unrestricted bodies. -/
theorem asymptotic_optimal_negative_radial_axis_bound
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
      (1-τ*unitHausdorff (K i))•f∉closure (K i) →
      ‖e i-f‖≤10*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let D := outwardSharpMomentCoefficient e₀
  let N := inwardLevelCapCoefficient e₀ τ
  have hN : 0<N := inward_level_cap_coefficient_pos e₀ hτ
  have hMom := asymptotic_optimal_moment_ratio e₀ he₀ hd K hAdm hPos hH hRatio
  obtain ⟨hPatch,_⟩ := asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hLarge := hPatch.eventually (Ioi_mem_nhds (show D-N/4<D by linarith))
  have hLow := hMom.eventually (Iio_mem_nhds (show D<D+N/4 by linarith))
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hCap := inward_scaled_cap_eventual_lower e₀ he₀ hd H hPos hH τ hτ
  filter_upwards [hAdm,hPos,hSmall,hLarge,hLow,hCap] with i ha hp hs hlarge hlow hcap
  intro f hf hmiss
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hnC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hnC hp
  dsimp only at hGeo
  obtain ⟨g,hg,hgf,hsep⟩ := inward_radial_deficiency_support C hcC hcv.closure hnC f hf hp
    (by linarith [show H i<1/64 from hs]) hτ hτ1 hGeo.1 hmiss
  have hG := (hcap g hg).trans (localized_inward_cap_moment_lower C hcC g hg hp hτ hτ1 hsep)
  have he_g : ‖e i-g‖≤8*Real.sqrt (H i) := by
    by_contra! hn
    have hBudget := local_patch_pair_budget C hcC hVC (e i) g hp hn
    rw [hLaw] at hBudget
    change localAmbientPatchMoment C (e i) (H i)+localAmbientPatchMoment C g (H i)≤unitMomentRatio (K i) at hBudget
    change N≤localAmbientPatchMoment C g (H i) at hG
    linarith only [hG,hBudget,hlarge,hlow,hN]
  calc
    ‖e i-f‖=‖(e i-g)+(g-f)‖ := by rw [sub_add_sub_cancel]
    _≤‖e i-g‖+‖g-f‖ := norm_add_le _ _
    _≤10*Real.sqrt (H i) := by
      change ‖g-f‖≤2*Real.sqrt (H i) at hgf
      linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_negative_radial_axis_bound
