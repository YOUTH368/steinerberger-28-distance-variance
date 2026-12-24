/- SPDX-License-Identifier: MIT -/
import SharpApexDefectTest
import SymmetricApexLocalization
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Error in replacing the actual weighted defect test by its values at
two genuine opposite axes, weighted by the actual patch masses. -/
theorem symmetric_radialDefectTest_general_bound
    (K:Set E) (hc:IsCompact K) (e:E) {h:ℝ} (hh:0<h)
    (hSep:8*Real.sqrt h<‖e-(-e)‖)
    (f:E→ℝ) (hf:Continuous f) (vPlus vMinus η M:ℝ)
    (hPlus:∀ x∈localAmbientPatch K e h, |f x-vPlus|≤η)
    (hMinus:∀ x∈localAmbientPatch K (-e) h, |f x-vMinus|≤η)
    (hSup:∀ x∈((K\closedBall 0 1)∪(closedBall 0 1\K)), |f x|≤M) :
    |radialDefectTest K h f - (vPlus*localAmbientPatchMoment K e h +
        vMinus*localAmbientPatchMoment K (-e) h)|≤
      η*(localAmbientPatchMoment K e h+localAmbientPatchMoment K (-e) h)+
      M*symmetricAmbientPatchRemainderMoment K e h := by
  let B := closedBall (0:E) 1
  let S := (K\B)∪(B\K)
  let U := localAmbientPatch K e h
  let V := localAmbientPatch K (-e) h
  let T := S\(U∪V)
  let A := (volume:Measure E).real B
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  let w : E→ℝ := fun x=>|‖x‖^2-1|
  let g : E→ℝ := fun x=>f x*w x
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hK := hc.isClosed.measurableSet
  have hS : MeasurableSet S := (hK.diff hB).union (hB.diff hK)
  have hU : MeasurableSet U := hS.inter isClosed_closedBall.measurableSet
  have hV : MeasurableSet V := hS.inter isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := hS.diff (hU.union hV)
  have hUsub : U⊆S := inter_subset_left
  have hVsub : V⊆S := inter_subset_left
  have hTsub : T⊆S := sdiff_subset
  have hdis : Disjoint U V := local_ambient_patch_disjoint K e (-e) h hSep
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
  have hg : IntegrableOn g S volume := by
    apply (hw.const_mul M).mono'
    · exact (hf.mul hcontw).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hS] with x hx
      change ‖f x*w x‖≤M*w x
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw0 x)]
      exact mul_le_mul_of_nonneg_right (hSup x hx) (hw0 x)
  have hloc (q:ℝ) (W:Set E) (hW:MeasurableSet W) (hWs:W⊆S)
      (hWd:∀ x∈W,|f x-q|≤η) :
      |(∫ x:E in W,g x)-q*(∫ x:E in W,w x)|≤
        η*(∫ x:E in W,w x) := by
    let b : E→ℝ := fun x=>(f x-q)*w x
    have hb : IntegrableOn b W volume := by
      have ht := (hg.mono_set hWs).sub ((hw.mono_set hWs).const_mul (q))
      convert ht using 1
      ext x
      simp only [b,g,Pi.sub_apply]
      ring
    have hEq : (∫ x:E in W,b x)=(∫ x:E in W,g x)-q*(∫ x:E in W,w x) := by
      have heq : b=g-(fun x=>q*w x) := by ext x; simp [b,g]; ring
      rw [heq]; simp only [Pi.sub_apply]; rw [integral_sub (hg.mono_set hWs) ((hw.mono_set hWs).const_mul _),integral_const_mul]
    rw [←hEq]
    calc
      |∫ x:E in W,b x|≤∫ x:E in W,|b x| := abs_integral_le_integral_abs
      _≤∫ x:E in W,η*w x := by
        apply setIntegral_mono_on hb.abs ((hw.mono_set hWs).const_mul _) hW
        intro x hx
        rw [show b x=(f x-q)*w x from rfl,abs_mul,abs_of_nonneg (hw0 x)]
        apply mul_le_mul_of_nonneg_right _ (hw0 x)
        exact hWd x hx
      _=_ := integral_const_mul _ _
  have hlocU := hloc vPlus U hU hUsub hPlus
  have hlocV := hloc vMinus V hV hVsub hMinus
  have hrem : |∫ x:E in T,g x|≤M*(∫ x:E in T,w x) := by
    calc
      |∫ x:E in T,g x|≤∫ x:E in T,|g x| := abs_integral_le_integral_abs
      _≤∫ x:E in T,M*w x := by
        apply setIntegral_mono_on (hg.mono_set hTsub).abs ((hw.mono_set hTsub).const_mul _) hT
        intro x hx
        change |f x*w x|≤M*w x
        rw [abs_mul,abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hSup x (hTsub hx)) (hw0 x)
      _=_ := integral_const_mul _ _
  have hspl := setIntegral_sdiff (hU.union hV) hg (union_subset hUsub hVsub)
  have hsum := setIntegral_union hdis hV (hg.mono_set hUsub) (hg.mono_set hVsub)
  have hfull : (∫ x:E in S,g x)=(∫ x:E in U,g x)+(∫ x:E in V,g x)+(∫ x:E in T,g x) := by
    change (∫ x:E in T,g x)=(∫ x:E in S,g x)-(∫ x:E in U∪V,g x) at hspl
    rw [hsum] at hspl
    linarith
  have hbound : |(∫ x:E in S,g x)-(vPlus*(∫ x:E in U,w x)+vMinus*(∫ x:E in V,w x))|≤
      η*((∫ x:E in U,w x)+(∫ x:E in V,w x))+M*(∫ x:E in T,w x) := by
    rw [hfull,show (∫ x:E in U,g x)+(∫ x:E in V,g x)+(∫ x:E in T,g x)-
        (vPlus*(∫ x:E in U,w x)+vMinus*(∫ x:E in V,w x))=
        ((∫ x:E in U,g x)-vPlus*(∫ x:E in U,w x))+
        ((∫ x:E in V,g x)-vMinus*(∫ x:E in V,w x))+(∫ x:E in T,g x) by ring]
    apply (abs_add_le _ _).trans
    have hh := add_le_add ((abs_add_le _ _).trans (add_le_add hlocU hlocV)) hrem
    nlinarith only [hh]
  have hDen : 0<A*P := mul_pos hA hP
  change |(∫ x:E in S,g x)/(A*P)-
      (vPlus*((∫ x:E in U,w x)/(A*P))+vMinus*((∫ x:E in V,w x)/(A*P)))| ≤
      η*((∫ x:E in U,w x)/(A*P)+(∫ x:E in V,w x)/(A*P))+
      M*((∫ x:E in T,w x)/(A*P))
  rw [show (∫ x:E in S,g x)/(A*P)-
      (vPlus*((∫ x:E in U,w x)/(A*P))+vMinus*((∫ x:E in V,w x)/(A*P)))=
      ((∫ x:E in S,g x)-(vPlus*(∫ x:E in U,w x)+vMinus*(∫ x:E in V,w x)))/(A*P) by ring,
      abs_div,abs_of_nonneg hDen.le]
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hbound hDen.le

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_radialDefectTest_general_bound
