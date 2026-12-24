/- SPDX-License-Identifier: MIT -/
import OutwardProductDefectLower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped Interval ENNReal
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Localized product Haar defect lower: any measurable subset of the full
symmetric difference containing all the relevant vertical segments suffices. -/
theorem product_localized_defect_ge_horizontal_profile
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2<(1-h)^2) (herr : h*(1+2*T^2)≤1/2)
    (hinner : ballSquared (1-h) ⊆ K)
    (houter : K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) (θ₀:E) (he₀ : ‖θ₀‖=1)
    (S:Set (ℝ×E)) (hSm:MeasurableSet S)
    (hSsub:S⊆(K\ballSquared 1)∪(ballSquared 1\K))
    (hSeg:∀ y∈closedBall (0:E) (Real.sqrt h*T),
      ∀ t∈Ioc (min (Real.sqrt (1-‖y‖^2)) (top K y))
        (max (Real.sqrt (1-‖y‖^2)) (top K y)),(t,y)∈S) :
    h^2*(∫ y : E in closedBall 0 (Real.sqrt h*T),
      (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3) ≤
      (∫ x : ℝ × E in S,
        |x.1^2+‖x.2‖^2-1| ∂((volume : Measure ℝ).prod (volume : Measure E))) := by
  let B := ballSquared (E:=E) 1
  let μ := (volume : Measure ℝ).prod (volume : Measure E)
  let f : ℝ×E→ℝ := fun x => |x.1^2+‖x.2‖^2-1|
  let g : E→ℝ := fun y => ∫ t:ℝ, S.indicator f (t,y)
  let D := closedBall (0:E) (Real.sqrt h*T)
  let Q : E→ℝ := fun y => (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3
  have hBclosed : IsClosed B := by
    unfold B ballSquared
    exact isClosed_le (by fun_prop) continuous_const
  have hS : MeasurableSet S := hSm
  have houtS : S ⊆ ballSquared (1+h) := by
    intro x hx
    rcases hSsub hx with hx | hx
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
    have hA : A⊆Slice := fun t ht=>hSeg y hy t ht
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
#print axioms OutwardTopGraph.product_localized_defect_ge_horizontal_profile
