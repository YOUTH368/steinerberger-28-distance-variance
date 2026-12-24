/- SPDX-License-Identifier: MIT -/
import OutwardAmbientLocalPatch
import SymmetricAsymptoticMomentSaturation
import OutwardDisjointPatchBudget
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized weighted radial moment lying outside the genuine radius
4√h patches centered at opposite attaining outward directions. -/
def symmetricAmbientPatchRemainderMoment (K:Set E) (e:E) (h:ℝ) : ℝ :=
  (∫ x:E in ((K\closedBall 0 1)∪(closedBall 0 1\K))\(localAmbientPatch K e h ∪ localAmbientPatch K (-e) h),
      |‖x‖^2-1|) /
    ((volume:Measure E).real (closedBall (0:E) 1)*h^(((Module.finrank ℝ E:ℝ)+3)/2))

/-- The genuine opposite localized patches plus their exact complement exhaust the
actual normalized moment budget. The remainder is nonnegative. -/
theorem symmetric_patch_remainder_eq_budget
    (K:Set E) (hc:IsCompact K) (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) {h:ℝ} (hh:0<h) (hsep:8*Real.sqrt h<‖e-(-e)‖) :
    0≤symmetricAmbientPatchRemainderMoment K e h ∧
    localAmbientPatchMoment K e h+localAmbientPatchMoment K (-e) h+symmetricAmbientPatchRemainderMoment K e h=
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let V := localAmbientPatch K (-e) h
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let φ : E→ℝ := fun x=>|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hU : MeasurableSet U := hS.inter isClosed_closedBall.measurableSet
  have hVmeas : MeasurableSet V := hS.inter isClosed_closedBall.measurableSet
  have hbS : Bornology.IsBounded S :=
    (hc.isBounded.subset sdiff_subset).union (isBounded_closedBall.subset sdiff_subset)
  have hSfin : (volume:Measure E) S≠∞ := hbS.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) S volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall S hS 0 R hR hSfin
  have hInt : IntegrableOn φ S volume := (hIntSq.sub (integrableOn_const hSfin)).abs
  have hUsub : U⊆S := inter_subset_left
  have hVsub : V⊆S := inter_subset_left
  have hdisj : Disjoint U V := local_ambient_patch_disjoint K e (-e) h hsep
  have hSplit := setIntegral_sdiff (hU.union hVmeas) hInt (union_subset hUsub hVsub)
  have hsum := setIntegral_union hdisj hVmeas (hInt.mono_set hUsub) (hInt.mono_set hVsub)
  have hEq := weighted_symmdiff_eq_normalized_defect K hK hc.isBounded hV
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  change (∫ x:E in S,φ x)=A*G at hEq
  have hRem0 : 0≤∫ x:E in S\(U∪V),φ x := integral_nonneg (fun x=>abs_nonneg _)
  change 0≤(∫ x:E in S\(U∪V),φ x)/(A*P) ∧
    (∫ x:E in U,φ x)/(A*P)+(∫ x:E in V,φ x)/(A*P)+(∫ x:E in S\(U∪V),φ x)/(A*P)=G/P
  refine ⟨div_nonneg hRem0 (mul_nonneg hA.le hP.le),?_⟩
  rw [hSplit,hEq,hsum,←add_div,←add_div]
  have hnum : (∫ x:E in U,φ x)+(∫ x:E in V,φ x)+(A*G-((∫ x:E in U,φ x)+(∫ x:E in V,φ x)))=A*G := by ring
  rw [hnum]
  field_simp


end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_patch_remainder_eq_budget
