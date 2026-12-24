/- SPDX-License-Identifier: MIT -/
import SymmetricApexLocalization
import OutwardNearApexAmbientMoment
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A third patch disjoint from both opposite patches lies in the
complement of their union and cannot exceed its true moment remainder. -/
theorem third_patch_moment_le_symmetric_remainder
    (K:Set E) (hc:IsCompact K) (e f:E) {h:ℝ} (hh:0<h)
    (hsep:8*Real.sqrt h<‖e-f‖) (hsepN:8*Real.sqrt h<‖(-e)-f‖) :
    localAmbientPatchMoment K f h≤symmetricAmbientPatchRemainderMoment K e h := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let V := localAmbientPatch K (-e) h
  let W := localAmbientPatch K f h
  let T := S\(U∪V)
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let w : E→ℝ := fun x=>|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hWsub : W⊆S := inter_subset_left
  have hWU : Disjoint U W := local_ambient_patch_disjoint K e f h hsep
  have hWV : Disjoint V W := local_ambient_patch_disjoint K (-e) f h hsepN
  have hWT : W⊆T := by
    intro x hx
    refine ⟨hWsub hx,?_⟩
    rintro (hU|hV)
    · exact Set.disjoint_left.mp hWU hU hx
    · exact Set.disjoint_left.mp hWV hV hx
  have hbS : Bornology.IsBounded S :=
    (hc.isBounded.subset sdiff_subset).union (isBounded_closedBall.subset sdiff_subset)
  have hSfin : (volume:Measure E) S≠∞ := hbS.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) S volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall S hS 0 R hR hSfin
  have hw : IntegrableOn w S volume := (hIntSq.sub (integrableOn_const hSfin)).abs
  have hIntT : IntegrableOn w T volume := hw.mono_set sdiff_subset
  have hMono : (∫ x:E in W,w x)≤∫ x:E in T,w x :=
    setIntegral_mono_set hIntT (ae_of_all _ fun x=>abs_nonneg _) (ae_of_all _ fun x hx=>hWT hx)
  exact div_le_div_of_nonneg_right hMono (mul_nonneg hA.le hP.le)

/-- Every true point with at least half of the maximal radial height
eventually lies near one of the opposite outward apex directions.
The natural angular distance here is projective (unoriented axes). -/
theorem symmetric_asymptotic_optimal_near_apex_projective_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ᶠ i in l, ∀ f:E, ∀ r:ℝ, ‖f‖=1 → (1+unitHausdorff (K i)/2≤r) →
      r•f∈closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖≤8*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let N := nearApexMomentCoefficient e₀
  have hN : 0<N := near_apex_coefficient_pos e₀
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
  have hLow := actual_near_apex_patch_moment_lower C hcC hcv.closure f hf hp hs.le hr hGeo.1 hGeo.2.1 hap
  rw [near_apex_coefficient_direction_independent f e₀ hf he₀] at hLow
  have hBudget := third_patch_moment_le_symmetric_remainder C hcC (e i) f hp hsE hsN
  exact (not_le_of_gt hrem) (hLow.trans hBudget)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.third_patch_moment_le_symmetric_remainder
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_near_apex_projective_bound
