/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticDefectAtom
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized weighted moment against an arbitrary continuous test
can be estimated using bounds only on the actual patch and support. -/
theorem radialDefectTest_general_constant_bound
    (K:Set E) (hc:IsCompact K) (e:E) {h:ℝ} (hh:0<h)
    (f:E→ℝ) (hf:Continuous f) (a ε M:ℝ)
    (hLoc:∀ x∈localAmbientPatch K e h, |f x-a|≤ε)
    (hRem:∀ x∈((K\closedBall 0 1)∪(closedBall 0 1\K))\localAmbientPatch K e h, |f x-a|≤M) :
    |radialDefectTest K h f - a*radialDefectTest K h (fun _=>1)|≤
      ε*localAmbientPatchMoment K e h+M*localAmbientPatchRemainderMoment K e h := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let w : E→ℝ := fun x=>|‖x‖^2-1|
  let g : E→ℝ := fun x=>(f x-a)*w x
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hU : MeasurableSet U := hS.inter isClosed_closedBall.measurableSet
  have hUsub : U⊆S := inter_subset_left
  have hRemsub : S\U⊆S := sdiff_subset
  have hbS : Bornology.IsBounded S :=
    (hc.isBounded.subset sdiff_subset).union (isBounded_closedBall.subset sdiff_subset)
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hcontw : Continuous w := by unfold w; fun_prop
  have hcontg : Continuous g := by unfold g; fun_prop
  have hw : IntegrableOn w S volume :=
    (hcontw.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set hR
  have hg : IntegrableOn g S volume :=
    (hcontg.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set hR
  have hTest : IntegrableOn (fun x=>f x*w x) S volume :=
    ((hf.mul hcontw).continuousOn.integrableOn_compact (isCompact_closedBall (0:E) R)).mono_set hR
  have hw0 (x:E) : 0≤w x := abs_nonneg _
  have hgU := hg.mono_set hUsub
  have hgRem := hg.mono_set hRemsub
  have hwU := hw.mono_set hUsub
  have hwRem := hw.mono_set hRemsub
  have hlocCmp : |∫ x:E in U,g x|≤ε*(∫ x:E in U,w x) := by
    calc
      |∫ x:E in U,g x|≤∫ x:E in U,|g x| := abs_integral_le_integral_abs
      _≤∫ x:E in U,ε*w x := by
        apply setIntegral_mono_on hgU.abs (hwU.const_mul _) hU
        intro x hx
        rw [show g x=(f x-a)*w x from rfl,abs_mul,abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hLoc x hx) (hw0 x)
      _=_ := integral_const_mul _ _
  have hremCmp : |∫ x:E in S\U,g x|≤M*(∫ x:E in S\U,w x) := by
    calc
      |∫ x:E in S\U,g x|≤∫ x:E in S\U,|g x| := abs_integral_le_integral_abs
      _≤∫ x:E in S\U,M*w x := by
        apply setIntegral_mono_on hgRem.abs (hwRem.const_mul _) (hS.diff hU)
        intro x hx
        rw [show g x=(f x-a)*w x from rfl,abs_mul,abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hRem x hx) (hw0 x)
      _=_ := integral_const_mul _ _
  have hSplit := setIntegral_sdiff hU hg hUsub
  have hFullBound : |∫ x:E in S,g x|≤ε*(∫ x:E in U,w x)+M*(∫ x:E in S\U,w x) := by
    have hEq : (∫ x:E in S,g x)=(∫ x:E in U,g x)+(∫ x:E in S\U,g x) := by linarith
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add hlocCmp hremCmp)
  have hTestDiff : (∫ x:E in S,g x)=(∫ x:E in S,f x*w x)-a*(∫ x:E in S,w x) := by
    have hEq : g=(fun x=>f x*w x)-(fun x=>a*w x) := by ext x; simp [g]; ring
    rw [hEq]
    simp only [Pi.sub_apply]
    rw [integral_sub hTest (hw.const_mul _),integral_const_mul]
  have hDen : 0<A*P := mul_pos hA hP
  change |(∫ x:E in S,f x*w x)/(A*P)-a*((∫ x:E in S,1*w x)/(A*P))|≤
    ε*((∫ x:E in U,w x)/(A*P))+M*((∫ x:E in S\U,w x)/(A*P))
  simp only [one_mul]
  have hEq : (∫ x:E in S,f x*w x)/(A*P)-a*((∫ x:E in S,w x)/(A*P))=
      (∫ x:E in S,g x)/(A*P) := by rw [hTestDiff]; ring
  rw [hEq,abs_div,abs_of_nonneg hDen.le]
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hFullBound hDen.le

/-- Exact total mass for arbitrary actual bounded measurable equal-volume
sets; this is a direct normalization of the signed moment identity. -/
theorem radialDefectTest_one_eq_moment
    (K:Set E) (hc:IsCompact K)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    {h:ℝ} (hh:0<h) :
    radialDefectTest K h (fun _=>1)=
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let B := closedBall (0:E) 1
  have hA : 0<(volume:Measure E).real B := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hEq := weighted_symmdiff_eq_normalized_defect K hc.isClosed.measurableSet hc.isBounded hV
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume B)
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  change (∫ x:E in ((K\B)∪(B\K)),|‖x‖^2-1|)=(volume:Measure E).real B*G at hEq
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  unfold radialDefectTest
  simp only [one_mul]
  change (∫ x:E in ((K\B)∪(B\K)),|‖x‖^2-1|)/((volume:Measure E).real B*P)=G/P
  rw [hEq]
  field_simp

end SharpMomentGeometry
#print axioms SharpMomentGeometry.radialDefectTest_general_constant_bound
#print axioms SharpMomentGeometry.radialDefectTest_one_eq_moment
