/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessVolume
import OutwardHorizontalDilation
import OutwardProductDefectLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def witnessDiff (c h:ℝ) : Set (ℝ×E) :=
  (calibratedConeWitness c h\ballSquared 1)∪(ballSquared 1\calibratedConeWitness c h)

def witnessRawMoment (c h:ℝ) : ℝ :=
  ∫ x:ℝ×E in witnessDiff c h, |x.1^2+‖x.2‖^2-1| ∂((volume : Measure ℝ).prod (volume : Measure E))

def witnessSliceMoment (c h:ℝ) (y:E) : ℝ :=
  let s := Real.sqrt (1-‖y‖^2)
  let a := 1+h-coneSlope c h*‖y‖
  ∫ z in min s a..max s a, |‖y‖^2+z^2-1|

/-- Exact Fubini identity for the actual witness moment, restricted to the
precise varying cone disk. -/
theorem eventually_witness_moment_fubini {c T:ℝ} (hc:0<c) (hc2:2<c^2)
    (hT:c+Real.sqrt (c^2-2)<T) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
      IntegrableOn (witnessSliceMoment c h : E→ℝ)
        (closedBall 0 (coneRootRadius c h)) volume ∧
      witnessRawMoment (E:=E) c h =
        ∫ y:E in closedBall 0 (coneRootRadius c h), witnessSliceMoment c h y := by
  filter_upwards [eventually_cone_diff_fiber (E:=E) hc hc2,
    eventually_calibrated_witness (E:=E) hc hc2, eventually_cone_parameters hc hc2,
    eventually_cone_mismatch_cylinder (E:=E) hc hc2 hT] with h hf Hw Hp Hsub
  dsimp only at Hw Hp Hsub
  rcases Hp with ⟨hR,hR1,hS,hunit,hq,hqa,hjoin,hslope⟩
  let K := calibratedConeWitness (E:=E) c h
  let B := ballSquared (E:=E) 1
  let S := witnessDiff (E:=E) c h
  let μ := (volume : Measure ℝ).prod (volume : Measure E)
  let f : ℝ×E→ℝ := fun x => |x.1^2+‖x.2‖^2-1|
  let g : E→ℝ := fun y => ∫ z:ℝ, S.indicator f (z,y)
  let D := closedBall (0:E) (coneRootRadius c h)
  let A := Icc (1-h*(c*T+T^2)) (1+h)
  let C := closedBall (0:E) (Real.sqrt h*T)
  have hBclosed : IsClosed B := by unfold B ballSquared; exact isClosed_le (by fun_prop) continuous_const
  have hSm : MeasurableSet S := (Hw.1.isClosed.measurableSet.diff hBclosed.measurableSet).union
    (hBclosed.measurableSet.diff Hw.1.isClosed.measurableSet)
  have hfin : μ S≠∞ := by
    apply measure_ne_top_of_subset Hsub
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hfc : Continuous f := by unfold f; fun_prop
  have hInt : IntegrableOn f S μ := Integrable.of_bound hfc.aestronglyMeasurable
      ((|1-h*(c*T+T^2)|+|1+h|)^2+(Real.sqrt h*T)^2+1) (by
    filter_upwards [ae_restrict_mem hSm] with x hx
    have hx' := Hsub hx
    have h1 : |x.1|≤|1-h*(c*T+T^2)|+|1+h| := by
      apply abs_le.mpr
      constructor
      · linarith only [hx'.1.1,neg_abs_le (1-h*(c*T+T^2)),abs_nonneg (1+h)]
      · linarith only [hx'.1.2,le_abs_self (1+h),abs_nonneg (1-h*(c*T+T^2))]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg x.2)
      (show ‖x.2‖≤Real.sqrt h*T by simpa only [mem_closedBall,dist_zero_right] using hx'.2) 2
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg x.1,sq_nonneg ‖x.2‖])
  have hfind : Integrable (S.indicator f) μ := (integrable_indicator_iff hSm).2 hInt
  have hg : Integrable g volume := hfind.integral_prod_right
  have hface (y:E) (hy:y∈D) : g y=witnessSliceMoment c h y := by
    have hyR : ‖y‖≤coneRootRadius c h := by simpa only [D,mem_closedBall,dist_zero_right] using hy
    have hy1 := hyR.trans_lt hR1
    let s := Real.sqrt (1-‖y‖^2)
    let a := 1+h-coneSlope c h*‖y‖
    let L := Ioc (min s a) (max s a)
    let fy : ℝ→ℝ := fun z=>|‖y‖^2+z^2-1|
    have ht := Hw.2.2.2.1 y hyR
    have hmem (z:ℝ) : (z,y)∈S ↔ z∈L := by
      have hh := hf y hy1 z
      dsimp only at hh
      rw [ht] at hh
      exact hh
    have heq (z:ℝ) : S.indicator f (z,y)=L.indicator fy z := by
      by_cases hz:z∈L
      · rw [indicator_of_mem ((hmem z).2 hz),indicator_of_mem hz]
        unfold f fy
        rw [add_comm (z^2)]
      · rw [indicator_of_notMem (fun h=>hz ((hmem z).1 h)),indicator_of_notMem hz]
    unfold g witnessSliceMoment
    simp_rw [heq]
    rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le
      ((min_le_left _ _).trans (le_max_left _ _))]
  have hzero (y:E) (hy:y∉D) : g y=0 := by
    have hyR : coneRootRadius c h<‖y‖ := lt_of_not_ge (fun hh=>hy (by simpa only [D,mem_closedBall,dist_zero_right] using hh))
    have hnone (z:ℝ) : (z,y)∉S := by
      intro hz
      have hy1 : ‖y‖≤1 := by
        rcases hz with hz|hz
        · exact rounded_horizontal_norm_le hz.1.1
        · have hB := hz.1
          change z^2+‖y‖^2≤(1:ℝ)^2 at hB
          nlinarith [norm_nonneg y]
      by_cases hb : ‖y‖<1
      · have htop := Hw.2.2.2.2.1 y hyR.le hb
        have hL := (hf y hb z).1 hz
        rw [htop,min_self,max_self] at hL
        exact (not_le_of_gt hL.1) hL.2
      · have he : ‖y‖=1 := le_antisymm hy1 (le_of_not_gt hb)
        rcases hz with hz|hz
        · have hz0 := rounded_boundary_vertical_zero (inv_pos.mpr hS) he hz.1.1
          apply hz.2
          change z^2+‖y‖^2≤(1:ℝ)^2
          simp [hz0,he]
        · have hB := hz.1
          change z^2+‖y‖^2≤(1:ℝ)^2 at hB
          have hz0 : z=0 := by rw [he] at hB; nlinarith
          apply hz.2
          refine ⟨ball_subset_rounded _ hz.1,?_⟩
          change z+coneSlope c h*‖y‖≤1+h
          simpa [hz0,he] using hqa
    unfold g
    simp_rw [fun z=>indicator_of_notMem (hnone z) f]
    simp
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hEq : g=D.indicator (witnessSliceMoment c h) := by
    funext y
    by_cases hy:y∈D
    · rw [indicator_of_mem hy]
      exact hface y hy
    · rw [indicator_of_notMem hy]
      exact hzero y hy
  rw [hEq] at hg
  constructor
  · exact (integrable_indicator_iff hD).mp hg
  · unfold witnessRawMoment
    rw [←integral_indicator hSm,integral_prod_symm _ hfind]
    change (∫ y:E,g y)=_
    rw [hEq,integral_indicator hD]

end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_witness_moment_fubini
