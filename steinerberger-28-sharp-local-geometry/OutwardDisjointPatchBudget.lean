/- SPDX-License-Identifier: MIT -/
import OutwardAmbientLocalPatch
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
open ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Actual local ambient patches are disjoint when their unit axes are
separated by more than eight square-root heights. -/
theorem local_ambient_patch_disjoint (K:Set E) (e f:E) (h:ℝ)
    (hsep:8*Real.sqrt h<‖e-f‖) :
    Disjoint (localAmbientPatch K e h) (localAmbientPatch K f h) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hxe := mem_closedBall.mp hx.2
  have hxf := mem_closedBall.mp hy.2
  have hd := dist_triangle e x f
  rw [dist_comm e x,dist_eq_norm e f] at hd
  linarith

/-- Normalized localized patch moments cannot together exceed the true
global normalized moment budget if the two actual patches are disjoint. -/
theorem local_patch_pair_budget
    (K:Set E) (hc:IsCompact K) (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e f:E) {h:ℝ} (hh:0<h)
    (hsep:8*Real.sqrt h<‖e-f‖) :
    localAmbientPatchMoment K e h+localAmbientPatchMoment K f h≤
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let V := localAmbientPatch K f h
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let φ : E→ℝ := fun x=>|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hU : MeasurableSet U := hS.inter isClosed_closedBall.measurableSet
  have hV' : MeasurableSet V := hS.inter isClosed_closedBall.measurableSet
  have hbS : Bornology.IsBounded S :=
    ((hc.isBounded.subset sdiff_subset).union (isBounded_closedBall.subset sdiff_subset))
  have hSfin : (volume:Measure E) S≠∞ := hbS.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) S volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall S hS 0 R hR hSfin
  have hInt : IntegrableOn φ S volume := (hIntSq.sub (integrableOn_const hSfin)).abs
  have hUsub : U⊆S := inter_subset_left
  have hVsub : V⊆S := inter_subset_left
  have hDis : Disjoint U V := local_ambient_patch_disjoint K e f h hsep
  have hsum : (∫ x:E in U,φ x)+(∫ x:E in V,φ x)≤∫ x:E in S,φ x := by
    rw [←setIntegral_union hDis hV' (hInt.mono_set hUsub) (hInt.mono_set hVsub)]
    exact setIntegral_mono_set hInt (ae_of_all _ fun x=>abs_nonneg _) (ae_of_all _ fun x hx=>
      union_subset hUsub hVsub hx)
  have hEq := weighted_symmdiff_eq_normalized_defect K hK hc.isBounded hV
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  change (∫ x:E in S,φ x)=A*G at hEq
  rw [hEq] at hsum
  change (∫ x:E in U,φ x)/(A*P)+(∫ x:E in V,φ x)/(A*P)≤G/P
  rw [←add_div]
  calc
    _ ≤ (A*G)/(A*P) := div_le_div_of_nonneg_right hsum (mul_nonneg hA.le hP.le)
    _ = _ := by field_simp
end OutwardTopGraph
#print axioms OutwardTopGraph.local_ambient_patch_disjoint
#print axioms OutwardTopGraph.local_patch_pair_budget
