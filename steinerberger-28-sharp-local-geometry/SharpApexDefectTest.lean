/- SPDX-License-Identifier: MIT -/
import SharpApexMomentLocalization
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual weighted radial defect tested against a real function. -/
def radialDefectTest (K:Set E) (h:ℝ) (f:E→ℝ) : ℝ :=
  (∫ x:E in ((K\closedBall 0 1)∪(closedBall 0 1\K)),
      f x*|‖x‖^2-1|) /
    ((volume:Measure E).real (closedBall (0:E) 1)*h^(((Module.finrank ℝ E:ℝ)+3)/2))

/-- Explicit bound for localized tests: variation on the patch and
residual mass on its complement. No equal-volume assumption is needed. -/
theorem radialDefectTest_sub_const_bound
    (K:Set E) (hc:IsCompact K) (e:E) {h:ℝ} (hh:0<h)
    (f:E→ℝ) (hf:Continuous f) {L M:ℝ} (hL:0≤L)
    (hLip:∀ x y, |f x-f y|≤L*dist x y) (hSup:∀ x, |f x|≤M) :
    |radialDefectTest K h f - f e * radialDefectTest K h (fun _=>1)|≤
      (4*L*Real.sqrt h)*localAmbientPatchMoment K e h+
      (2*M)*localAmbientPatchRemainderMoment K e h := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let w : E→ℝ := fun x=>|‖x‖^2-1|
  let g : E→ℝ := fun x=>(f x-f e)*w x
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
  have hSfin : (volume:Measure E) S≠∞ := hbS.measure_lt_top.ne
  obtain ⟨R,hR⟩ := hbS.subset_closedBall (0:E)
  have hIntSq : IntegrableOn (fun x:E=>‖x‖^2) S volume := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall S hS 0 R hR hSfin
  have hw : IntegrableOn w S volume := (hIntSq.sub (integrableOn_const hSfin)).abs
  have hw0 (x:E) : 0≤w x := abs_nonneg _
  have hcontw : Continuous w := by unfold w; fun_prop
  have hcontg : Continuous g := by unfold g; fun_prop
  have hTest : IntegrableOn (fun x=>f x*w x) S volume := by
    apply (hw.const_mul M).mono'
    · exact (hf.mul hcontw).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hSup x) (hw0 x)
  have hg : IntegrableOn g S volume := by
    have ht := hTest.sub (hw.const_mul (f e))
    convert ht using 1
    ext x
    simp only [g,Pi.sub_apply]
    ring
  have hDiff (x:E) : |f x-f e|≤2*M := by
    calc
      |f x-f e|≤|f x|+|f e| := abs_sub _ _
      _≤2*M := by linarith [hSup x,hSup e]
  have hgU := hg.mono_set hUsub
  have hgRem := hg.mono_set hRemsub
  have hwU := hw.mono_set hUsub
  have hwRem := hw.mono_set hRemsub
  have hlocCmp : |∫ x:E in U,g x|≤(4*L*Real.sqrt h)*(∫ x:E in U,w x) := by
    calc
      |∫ x:E in U,g x|≤∫ x:E in U,|g x| := abs_integral_le_integral_abs
      _≤∫ x:E in U,(4*L*Real.sqrt h)*w x := by
        apply setIntegral_mono_on hgU.abs (hwU.const_mul _) hU
        intro x hx
        have hdx : dist x e≤4*Real.sqrt h := hx.2
        rw [show g x=(f x-f e)*w x from rfl,abs_mul,abs_of_nonneg (hw0 x)]
        apply mul_le_mul_of_nonneg_right _ (hw0 x)
        calc
          |f x-f e|≤L*dist x e := hLip x e
          _≤L*(4*Real.sqrt h) := mul_le_mul_of_nonneg_left hdx hL
          _=4*L*Real.sqrt h := by ring
      _=_ := integral_const_mul _ _
  have hremCmp : |∫ x:E in S\U,g x|≤(2*M)*(∫ x:E in S\U,w x) := by
    calc
      |∫ x:E in S\U,g x|≤∫ x:E in S\U,|g x| := abs_integral_le_integral_abs
      _≤∫ x:E in S\U,(2*M)*w x := by
        apply setIntegral_mono_on hgRem.abs (hwRem.const_mul _) (hS.diff hU)
        intro x _
        rw [show g x=(f x-f e)*w x from rfl,abs_mul,abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hDiff x) (hw0 x)
      _=_ := integral_const_mul _ _
  have hSplit := setIntegral_sdiff hU hg hUsub
  have hFullBound : |∫ x:E in S,g x|≤(4*L*Real.sqrt h)*(∫ x:E in U,w x)+(2*M)*(∫ x:E in S\U,w x) := by
    have hEq : (∫ x:E in S,g x)=(∫ x:E in U,g x)+(∫ x:E in S\U,g x) := by linarith
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add hlocCmp hremCmp)
  have hTestDiff : (∫ x:E in S,g x)=(∫ x:E in S,f x*w x)-f e*(∫ x:E in S,w x) := by
    have hEq : g=(fun x=>f x*w x)-(fun x=>f e*w x) := by ext x; simp [g]; ring
    rw [hEq]; simp only [Pi.sub_apply]; rw [integral_sub hTest (hw.const_mul _),integral_const_mul]
  have hDen : 0<A*P := mul_pos hA hP
  change |(∫ x:E in S,f x*w x)/(A*P)-f e*((∫ x:E in S,1*w x)/(A*P))|≤
    (4*L*Real.sqrt h)*((∫ x:E in U,w x)/(A*P))+
      (2*M)*((∫ x:E in S\U,w x)/(A*P))
  simp only [one_mul]
  have hEq : (∫ x:E in S,f x*w x)/(A*P)-f e*((∫ x:E in S,w x)/(A*P))=
      (∫ x:E in S,g x)/(A*P) := by rw [hTestDiff]; ring
  rw [hEq,abs_div,abs_of_nonneg hDen.le]
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hFullBound hDen.le

end SharpMomentGeometry
#print axioms SharpMomentGeometry.radialDefectTest_sub_const_bound
