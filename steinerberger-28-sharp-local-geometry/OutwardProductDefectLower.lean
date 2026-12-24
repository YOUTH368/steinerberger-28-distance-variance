/- SPDX-License-Identifier: MIT -/
import OutwardTopSliceGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped Interval ENNReal

namespace OutwardTopGraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every horizontal point in the scaled disk admits a unit-ray parametrization. -/
theorem horizontal_ray (h T:ℝ) (hh:0<h) (θ₀:E) (he₀:‖θ₀‖=1)
    (y:E) (hy : y∈closedBall 0 (Real.sqrt h*T)) :
    ∃ θ:E, ‖θ‖=1 ∧ ∃ t∈Icc 0 T, (Real.sqrt h*t) • θ=y ∧
      t^2=‖y‖^2/h := by
  let t := ‖y‖/Real.sqrt h
  have hs : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
  have hy' : ‖y‖≤Real.sqrt h*T := by simpa only [mem_closedBall,dist_zero_right] using hy
  have ht : t∈Icc 0 T := ⟨div_nonneg (norm_nonneg _) hs.le,
    (div_le_iff₀ hs).2 (by simpa only [mul_comm] using hy')⟩
  have hrepr : Real.sqrt h*t=‖y‖ := by
    unfold t
    field_simp
  have hsq : t^2=‖y‖^2/h := by
    unfold t
    rw [div_pow,Real.sq_sqrt hh.le]
  by_cases h0 : y=0
  · refine ⟨θ₀,he₀,t,ht,?_,hsq⟩
    rw [hrepr,h0,norm_zero,zero_smul]
  · have hy0 : ‖y‖≠0 := norm_ne_zero_iff.mpr h0
    let θ := ‖y‖⁻¹ • y
    refine ⟨θ,?_,t,ht,?_,hsq⟩
    · unfold θ
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hy0]
    · rw [hrepr]
      unfold θ
      rw [smul_smul,mul_inv_cancel₀ hy0,one_smul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Full horizontal-disk form of the physical vertical segment estimate. -/
theorem horizontal_physical_slice_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2<(1-h)^2) (herr : h*(1+2*T^2)≤1/2)
    (hinner : ballSquared (1-h) ⊆ K)
    (houter : K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) (θ₀:E) (he₀ : ‖θ₀‖=1)
    {y:E} (hy : y∈closedBall 0 (Real.sqrt h*T)) :
    let s := Real.sqrt (1-‖y‖^2)
    (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3 ≤
       (∫ r in min s (top K y)..max s (top K y), |‖y‖^2+r^2-1|)/h^2 := by
  obtain ⟨θ,he,t,ht,hyrepr,htsq⟩ := horizontal_ray h T hh θ₀ he₀ y hy
  have hh' := radial_physical_slice_lower K hc hcv hh hh1 hsafe herr hinner houter hapex θ he ht
  dsimp only at hh'
  unfold radialProfile at hh'
  rw [hyrepr,htsq] at hh'
  have heq : ‖y‖^2/h/2=‖y‖^2/(2*h) := by ring
  rwa [heq] at hh'

/-- Actual weighted symmetric-difference integral in product Haar
coordinates, bounded below by the integrated actual normalized top profile
over the physical horizontal disk. -/
theorem product_defect_ge_horizontal_profile
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2<(1-h)^2) (herr : h*(1+2*T^2)≤1/2)
    (hinner : ballSquared (1-h) ⊆ K)
    (houter : K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) (θ₀:E) (he₀ : ‖θ₀‖=1) :
    h^2*(∫ y : E in closedBall 0 (Real.sqrt h*T),
      (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3) ≤
      (∫ x : ℝ × E in (K\ballSquared 1)∪(ballSquared 1\K),
        |x.1^2+‖x.2‖^2-1| ∂((volume : Measure ℝ).prod (volume : Measure E))) := by
  let B := ballSquared (E:=E) 1
  let S := (K\B)∪(B\K)
  let μ := (volume : Measure ℝ).prod (volume : Measure E)
  let f : ℝ×E→ℝ := fun x => |x.1^2+‖x.2‖^2-1|
  let g : E→ℝ := fun y => ∫ t:ℝ, S.indicator f (t,y)
  let D := closedBall (0:E) (Real.sqrt h*T)
  let Q : E→ℝ := fun y => (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3
  have hBclosed : IsClosed B := by
    unfold B ballSquared
    exact isClosed_le (by fun_prop) continuous_const
  have hS : MeasurableSet S := (hc.isClosed.measurableSet.diff hBclosed.measurableSet).union
    (hBclosed.measurableSet.diff hc.isClosed.measurableSet)
  have houtS : S ⊆ ballSquared (1+h) := by
    intro x hx
    rcases hx with hx | hx
    · exact houter hx.1
    · have hn := hx.1
      change x.1^2+‖x.2‖^2≤(1:ℝ)^2 at hn
      change x.1^2+‖x.2‖^2≤(1+h)^2
      nlinarith
  have hsub : S ⊆ Icc (-(1+h)) (1+h) ×ˢ closedBall (0:E) (1+h) := by
    intro x hx
    have hn := houtS hx
    change x.1^2+‖x.2‖^2≤(1+h)^2 at hn
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖x.2‖]
    · rw [mem_closedBall,dist_zero_right]
      nlinarith [norm_nonneg x.2,sq_nonneg x.1]
  have hfin : μ S≠∞ := by
    apply measure_ne_top_of_subset hsub
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hfc : Continuous f := by unfold f; fun_prop
  have hfint : IntegrableOn f S μ := by
    apply Integrable.of_bound hfc.aestronglyMeasurable ((1+h)^2+1)
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    have hn := houtS hx
    change x.1^2+‖x.2‖^2≤(1+h)^2 at hn
    constructor <;> nlinarith
  have hfind : Integrable (S.indicator f) μ := (integrable_indicator_iff hS).2 hfint
  have hgInt : Integrable g volume := hfind.integral_prod_right
  have hg_nonneg (y:E) : 0≤g y := by
    apply integral_nonneg
    intro t
    exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hr : 0<1-h := by linarith
  have hDin : D ⊆ ball (0:E) (1-h) := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    have hy' : ‖y‖≤Real.sqrt h*T := by simpa only [D,mem_closedBall,dist_zero_right] using hy
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hy' 2
    rw [mul_pow,Real.sq_sqrt hh.le] at hsq
    exact hsq.trans_lt hsafe
  have htop : ConcaveOn ℝ (closedBall (0:E) (1-h)) (top K) :=
    top_concaveOn K hc hcv _ (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have ctop : ContinuousOn (top K) D :=
    htop.continuousOn_interior.mono (hDin.trans ball_subset_interior_closedBall)
  have cQ : ContinuousOn Q D := by unfold Q; fun_prop
  have hQInt : IntegrableOn Q D volume := ContinuousOn.integrableOn_compact (isCompact_closedBall (0:E) (Real.sqrt h*T)) cQ
  have hpoint (y:E) (hy:y∈D) : h^2*Q y≤g y := by
    let s := Real.sqrt (1-‖y‖^2)
    let A := Ioc (min s (top K y)) (max s (top K y))
    let Slice := {t:ℝ | (t,y)∈S}
    let fy : ℝ→ℝ := fun t => |‖y‖^2+t^2-1|
    have hyball := hDin hy
    have hy' : y∈closedBall (0:E) (1-h) := ball_subset_closedBall hyball
    have hy1 : ‖y‖≤1 := by
      rw [mem_closedBall,dist_zero_right] at hy'
      linarith
    have h0 : ((0:ℝ),y)∈K := vertical_zero_mem K hinner hy'
    have hA : A⊆Slice := vertical_segment_in_symmetric_difference K hc hcv h0 hy1
    have hSlice : MeasurableSet Slice := hS.preimage (by fun_prop)
    have hSliceSub : Slice⊆ Icc (-(1+h)) (1+h) := fun t ht => (hsub ht).1
    have hSliceFin : (volume : Measure ℝ) Slice≠∞ :=
      measure_ne_top_of_subset hSliceSub measure_Icc_lt_top.ne
    let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict Slice) :=
      isFiniteMeasure_restrict.mpr hSliceFin
    have hInt : IntegrableOn fy Slice volume := by
      apply Integrable.of_bound (by unfold fy; fun_prop) ((1+h)^2+1)
      filter_upwards [ae_restrict_mem hSlice] with t ht
      have hn := houtS ht
      change t^2+‖y‖^2≤(1+h)^2 at hn
      rw [Real.norm_eq_abs]
      unfold fy
      rw [abs_abs,abs_le]
      constructor <;> nlinarith
    have heq (t:ℝ) : S.indicator f (t,y)=Slice.indicator fy t := by
      by_cases ht : t∈Slice
      · rw [indicator_of_mem (show (t,y)∈S from ht),indicator_of_mem ht]
        change |t^2+‖y‖^2-1|=|‖y‖^2+t^2-1|
        rw [add_comm (t^2) (‖y‖^2)]
      · rw [indicator_of_notMem (show (t,y)∉S from ht),indicator_of_notMem ht]
    have hg : g y = ∫ t:ℝ in Slice, fy t := by
      unfold g
      simp_rw [heq]
      rw [integral_indicator hSlice]
    rw [hg]
    have hmono := setIntegral_mono_set hInt
      (ae_of_all _ (fun t => abs_nonneg (‖y‖^2+t^2-1)))
      (ae_of_all _ (fun t ht => hA ht))
    have hlower := horizontal_physical_slice_lower K hc hcv hh hh1 hsafe herr hinner houter hapex θ₀ he₀ hy
    dsimp only at hlower
    change Q y≤(∫ r in min s (top K y)..max s (top K y), fy r)/h^2 at hlower
    have hh2 : 0<h^2 := by positivity
    have hmul := (le_div_iff₀ hh2).mp hlower
    rw [intervalIntegral.integral_of_le ((min_le_left _ _).trans (le_max_left _ _))] at hmul
    have hmul' : h^2*Q y≤∫ r in A, fy r := by simpa only [mul_comm] using hmul
    exact hmul'.trans hmono
  have hDisk := setIntegral_mono_on (hQInt.const_mul (h^2)) (hgInt.integrableOn) hD hpoint
  rw [integral_const_mul] at hDisk
  have hall : (∫ y in D, g y) ≤ ∫ y : E, g y :=
    setIntegral_le_integral hgInt (ae_of_all (volume : Measure E) hg_nonneg)
  change h^2*(∫ y in D, Q y)≤∫ x in S, f x ∂μ
  rw [←integral_indicator hS,integral_prod_symm _ hfind]
  exact hDisk.trans hall

end OutwardTopGraph
#print axioms OutwardTopGraph.horizontal_ray
#print axioms OutwardTopGraph.horizontal_physical_slice_lower
#print axioms OutwardTopGraph.product_defect_ge_horizontal_profile
