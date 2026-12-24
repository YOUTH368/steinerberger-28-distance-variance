/- SPDX-License-Identifier: MIT -/
import SharpAffineHausdorffScaling
import ConvexGeometryCore
import ConvexVarianceHausdorffMomentCriterion
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Central symmetry about the physical center a. -/
def centerSymmetric (K:Set E) (a:E) : Prop := ∀ x∈K, a-(x-a)∈K

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centerSymmetric_closure (K:Set E) (a:E) (hs: centerSymmetric K a) :
    centerSymmetric (closure K) a := by
  let f : E→E := fun x=>a-(x-a)
  have hfc : Continuous f := by unfold f; fun_prop
  have hSet : K ⊆ f ⁻¹' closure K := fun x hx=>subset_closure (hs x hx)
  exact fun x hx=>closure_minimal hSet (isClosed_closure.preimage hfc) hx

/-- Exact normalization of arbitrary positive-volume convex K using the
actual centroid and equal-volume ball radius. The centered unit body
preserves normalized variance and the dimensionless Hausdorff distance. -/
theorem actual_symmetric_affine_unit_normalization (K:Set E) (hcv:Convex ℝ K)
    {r:ℝ} (hr:0<r) :
    let a := ∫ x:E,x ∂normalizedVolume K
    let B := closedBall a r
    centerSymmetric K a →
    (volume:Measure E) B=(volume:Measure E) K →
    ∃ L:Set E, IsClosed L ∧ Convex ℝ L ∧
      (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) L ∧
      (∫ x:E,x ∂normalizedVolume L)=0 ∧ (∀ x∈L,-x∈L) ∧
      hausdorffDist L (closedBall (0:E) 1)=hausdorffDist (closure K) B/r ∧
      ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume B) =
        r^2*(ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
          ConvexDistancePolar.pairDistanceVariance (unitBallProb : Measure E)) := by
  dsimp only
  intro hSym hV
  let a := ∫ x:E,x ∂normalizedVolume K
  let B := closedBall a r
  let C := closedBall (0:E) 1
  let Kc := closure K
  let f : E→E := fun x=>a+r•x
  let L := f ⁻¹' Kc
  have hfc : Continuous f := by unfold f; fun_prop
  obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure K hcv
  have hV' : (volume:Measure E) B=(volume:Measure E) Kc := hV.trans hVol.symm
  have hK0 : (volume:Measure E) Kc≠0 := hV'.symm.trans_ne (measure_closedBall_pos volume a hr).ne'
  have hKt : (volume:Measure E) Kc≠∞ := hV'.symm.trans_ne measure_closedBall_lt_top.ne
  have hbK := convex_isBounded_of_positive_finite_volume Kc isClosed_closure.measurableSet hcv.closure hK0 hKt
  have hLcl : IsClosed L := isClosed_closure.preimage hfc
  have hLcv : Convex ℝ L := (hcv.closure.translate_preimage_right a).smul_preimage r
  have hCB : f ⁻¹' B=C := by
    have h := affinity_preimage_closedBall a r 1 hr
    simpa only [mul_one] using h
  have hLV : (volume:Measure E) C=(volume:Measure E) L := by
    rw [←hCB,volume_affinity_preimage B isClosed_closedBall.measurableSet a r hr]
    change _=(volume:Measure E) (f ⁻¹' Kc)
    rw [volume_affinity_preimage Kc isClosed_closure.measurableSet a r hr,hV']
  have hL0 : (volume:Measure E) L≠0 := hLV.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hLt : (volume:Measure E) L≠∞ := hLV.symm.trans_ne measure_closedBall_lt_top.ne
  have hbL := convex_isBounded_of_positive_finite_volume L hLcl.measurableSet hLcv hL0 hLt
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hL0 hLt
  let _ : IsProbabilityMeasure (normalizedVolume C) := normalizedVolume_probability C
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hMap : (normalizedVolume L).map f=normalizedVolume Kc :=
    normalizedVolume_map_affinity Kc isClosed_closure.measurableSet a r hr
  have hMapB : (normalizedVolume C).map f=normalizedVolume B := by
    rw [←hCB]
    exact normalizedVolume_map_affinity B isClosed_closedBall.measurableSet a r hr
  have hfi := normalizedVolume_integrable_id L hLcl.measurableSet hbL
  have hfs : Integrable (fun x:E=>r•x) (normalizedVolume L) := hfi.smul r
  have hc : (∫ x:E,x ∂normalizedVolume L)=0 := by
    have hh : a=a+r•(∫ x:E,x ∂normalizedVolume L) := calc
      a = ∫ x:E,x ∂((normalizedVolume L).map f) := by rw [hMap,hLaw]
      _ = ∫ x:E,(a+r•x) ∂normalizedVolume L :=
        integral_map hfc.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable
      _ = _ := by rw [integral_add (integrable_const a) hfs,integral_smul,
          integral_const,probReal_univ,one_smul]
    have hz : r•(∫ x:E,x ∂normalizedVolume L)=0 := add_left_cancel (hh.symm.trans (add_zero a).symm)
    exact (smul_eq_zero.mp hz).resolve_left hr.ne'
  have hfSurj : Function.Surjective f := by
    intro x
    refine ⟨r⁻¹•(x-a),?_⟩
    unfold f
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have hImL : f '' L=Kc := image_preimage_eq _ hfSurj
  have hImC : f '' C=B := by rw [←hCB]; exact image_preimage_eq _ hfSurj
  have hLn : L.Nonempty := by
    by_contra hn
    exact hL0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hCn : C.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  have hH := affine_hausdorffDist_scale a r hr L C hLn hCn hbL isBounded_closedBall
  change hausdorffDist (f '' L) (f '' C)=r*hausdorffDist L C at hH
  rw [hImL,hImC] at hH
  have hH' : hausdorffDist L C=hausdorffDist Kc B/r := by rw [hH,mul_comm r,mul_div_cancel_right₀ _ hr.ne']
  have hVK : ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)=
      r^2*ConvexDistancePolar.pairDistanceVariance (normalizedVolume L) := by
    rw [←hLaw,←hMap]
    exact pairDistanceVariance_map_affinity (normalizedVolume L) a r hr
  have hVB : ConvexDistancePolar.pairDistanceVariance (normalizedVolume B)=
      r^2*ConvexDistancePolar.pairDistanceVariance (normalizedVolume C) := by
    rw [←hMapB]
    exact pairDistanceVariance_map_affinity (normalizedVolume C) a r hr
  have hSymL : ∀ x∈L,-x∈L := by
    intro x hx
    have hS := centerSymmetric_closure K a hSym (a+r•x) hx
    change a-(a+r•x-a)∈Kc at hS
    change a+r•(-x)∈Kc
    have he : a-(a+r•x-a)=a+r•(-x) := by rw [add_sub_cancel_left,smul_neg,sub_eq_add_neg]
    rwa [he] at hS
  refine ⟨L,hLcl,hLcv,hLV,hc,hSymL,hH',?_⟩
  rw [hVK,hVB]
  change r^2*ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
    r^2*ConvexDistancePolar.pairDistanceVariance (normalizedVolume C)=
      r^2*(ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume C))
  ring

end SharpMomentGeometry
#print axioms SharpMomentGeometry.actual_symmetric_affine_unit_normalization
