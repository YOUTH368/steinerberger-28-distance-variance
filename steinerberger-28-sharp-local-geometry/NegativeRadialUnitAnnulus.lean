/- SPDX-License-Identifier: MIT -/
import SharpActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Recover actual compact convex closure and both Hausdorff annular
inclusions from genuine normalized admissibility. -/
theorem unit_admissible_closure_annulus (K:Set E) (hAdm:unitAdmissible K)
    (hPos:0<unitHausdorff K) :
    IsCompact (closure K) ∧ Convex ℝ (closure K) ∧
    closedBall (0:E) (1-unitHausdorff K)⊆closure K ∧
    closure K⊆closedBall (0:E) (1+unitHausdorff K) := by
  rcases hAdm with ⟨hcv,hV,hcenter⟩
  let C := closure K
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure K hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hneC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hHC : hausdorffDist C B=unitHausdorff K := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hneC (hHC ▸ hPos)
  dsimp only at hGeo
  rw [hHC] at hGeo
  exact ⟨hcC,hcv.closure,hGeo.1,hGeo.2.1⟩

#print axioms unit_admissible_closure_annulus
end SharpMomentGeometry
