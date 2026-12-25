/- SPDX-License-Identifier: MIT -/
import NegativeRadialLevelAxisBound
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For asymptotically sharp centrally symmetric bodies, all fixed-height
inward radial deficiencies eventually lie within 10√h of one of the
two antipodal attaining outward directions. -/
theorem symmetric_asymptotic_optimal_negative_radial_projective_bound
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
      (1-τ*unitHausdorff (K i))•f∉closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖≤10*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let N := inwardLevelCapCoefficient e₀ τ
  have hN : 0<N := inward_level_cap_coefficient_pos e₀ hτ
  obtain ⟨_,_,hRem⟩ := symmetric_asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hRemSmall := hRem.eventually (Iio_mem_nhds hN)
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hCap := inward_scaled_cap_eventual_lower e₀ he₀ hd H hPos hH τ hτ
  filter_upwards [hAdm,hPos,hSmall,hRemSmall,hCap] with i ha hp hs hrem hcap
  intro f hf hmiss
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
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
  have hmin : min ‖e i-g‖ ‖(-e i)-g‖≤8*Real.sqrt (H i) := by
    by_contra! hn
    have hsE : 8*Real.sqrt (H i)<‖e i-g‖ := hn.trans_le (min_le_left _ _)
    have hsN : 8*Real.sqrt (H i)<‖(-e i)-g‖ := hn.trans_le (min_le_right _ _)
    have hBudget := third_patch_moment_le_symmetric_remainder C hcC (e i) g hp hsE hsN
    exact (not_le_of_gt hrem) (hG.trans hBudget)
  rcases le_total ‖e i-g‖ ‖(-e i)-g‖ with h|h
  · rw [min_eq_left h] at hmin
    refine (min_le_left _ _).trans ?_
    calc
      ‖e i-f‖=‖(e i-g)+(g-f)‖ := by rw [sub_add_sub_cancel]
      _≤‖e i-g‖+‖g-f‖ := norm_add_le _ _
      _≤10*Real.sqrt (H i) := by
        change ‖g-f‖≤2*Real.sqrt (H i) at hgf
        linarith
  · rw [min_eq_right h] at hmin
    refine (min_le_right _ _).trans ?_
    calc
      ‖(-e i)-f‖=‖((-e i)-g)+(g-f)‖ := by rw [sub_add_sub_cancel]
      _≤‖(-e i)-g‖+‖g-f‖ := norm_add_le _ _
      _≤10*Real.sqrt (H i) := by
        change ‖g-f‖≤2*Real.sqrt (H i) at hgf
        linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_negative_radial_projective_bound
