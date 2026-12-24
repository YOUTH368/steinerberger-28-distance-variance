/- SPDX-License-Identifier: MIT -/
import InwardCapTransverseMoment
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Interval InnerProductSpace

namespace InwardCapMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def productCap (h : ℝ) : Set (ℝ × E) :=
  {x | x.1 ∈ Icc (1-h) 1 ∧ x.1^2+‖x.2‖^2≤1}

theorem measurableSet_productCap (h : ℝ) : MeasurableSet (productCap (E:=E) h) := by
  unfold productCap
  have hcont : Continuous (fun z : ℝ × E => z.1^2+‖z.2‖^2) := by fun_prop
  exact (measurableSet_Icc.preimage continuous_fst.measurable).inter (isClosed_le hcont continuous_const).measurableSet

/-- Exact weighted cap integral in orthogonal product coordinates. -/
theorem product_cap_weighted_moment {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hm : 0 < Module.finrank ℝ E) :
    (∫ x : ℝ × E in productCap h, 1-x.1^2-‖x.2‖^2 ∂((volume : Measure ℝ).prod (volume : Measure E))) =
      (2/((Module.finrank ℝ E:ℝ)+2))*
      (volume : Measure E).real (closedBall (0:E) 1) *
      (∫ s : ℝ in (1-h)..1, (1-s^2)^(((Module.finrank ℝ E:ℝ)+2)/2)) := by
  let T := productCap (E:=E) h
  let I := Icc (1-h) 1
  let μ := (volume : Measure ℝ).prod (volume : Measure E)
  let f : ℝ × E → ℝ := fun x => 1-x.1^2-‖x.2‖^2
  let C := (2/((Module.finrank ℝ E:ℝ)+2))*(volume : Measure E).real (closedBall (0:E) 1)
  let p := ((Module.finrank ℝ E:ℝ)+2)/2
  have hT : MeasurableSet T := measurableSet_productCap h
  have hI : MeasurableSet I := measurableSet_Icc
  have hsub : T ⊆ I ×ˢ closedBall (0:E) 1 := by
    intro x hx
    change x.1∈I ∧ x.1^2+‖x.2‖^2≤1 at hx
    refine ⟨hx.1, ?_⟩
    rw [mem_closedBall,dist_zero_right]
    nlinarith [hx.2, sq_nonneg x.1, norm_nonneg x.2]
  have hfin : μ T ≠ ∞ := by
    apply measure_ne_top_of_subset hsub
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  let _ : IsFiniteMeasure (μ.restrict T) := isFiniteMeasure_restrict.mpr hfin
  have hfcont : Continuous f := by unfold f; fun_prop
  have hfint : IntegrableOn f T μ := by
    apply Integrable.of_bound hfcont.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem hT] with x hx
    change x.1∈I ∧ x.1^2+‖x.2‖^2≤1 at hx
    have hn : 0≤f x := by dsimp [f]; linarith [hx.2]
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [f]
    nlinarith
  have hIndicator : Integrable (T.indicator f) μ := (integrable_indicator_iff hT).2 hfint
  have hslice (s : ℝ) :
      (∫ w:E, T.indicator f (s,w)) = I.indicator (fun s => C*(1-s^2)^p) s := by
    by_cases hs : s∈I
    · rw [indicator_of_mem hs]
      have hs0 : 0≤s := by dsimp [I] at hs; linarith [hs.1]
      have hs1 : s≤1 := hs.2
      have hA : 0≤1-s^2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
      have hsec (w:E) : (s,w)∈T ↔ w∈closedBall 0 (Real.sqrt (1-s^2)) := by
        change s∈I ∧ s^2+‖w‖^2≤1 ↔ _
        rw [and_iff_right hs, mem_closedBall,dist_zero_right]
        have he := Real.sq_sqrt hA
        have hr := Real.sqrt_nonneg (1-s^2)
        constructor <;> intro h
        · exact (sq_le_sq₀ (norm_nonneg w) hr).mp (by linarith)
        · have := (sq_le_sq₀ (norm_nonneg w) hr).mpr h
          linarith
      have hEq (w:E) : T.indicator f (s,w) =
          (closedBall (0:E) (Real.sqrt (1-s^2))).indicator (fun x:E => 1-s^2-‖x‖^2) w := by
        by_cases hw : w∈closedBall 0 (Real.sqrt (1-s^2))
        · rw [indicator_of_mem ((hsec w).mpr hw),indicator_of_mem hw]
        · rw [indicator_of_notMem (fun h => hw ((hsec w).mp h)),indicator_of_notMem hw]
      simp_rw [hEq]
      rw [integral_indicator isClosed_closedBall.measurableSet]
      exact transverse_weighted_sqrt_ball (E:=E) (1-s^2) hA hm
    · rw [indicator_of_notMem hs]
      have hEq (w:E) : T.indicator f (s,w)=0 :=
        indicator_of_notMem (fun hw => hs hw.1) _
      simp_rw [hEq]
      exact integral_zero E ℝ
  change (∫ x : ℝ × E in T, f x ∂μ) = C*(∫ s : ℝ in (1-h)..1, (1-s^2)^p)
  rw [← integral_indicator hT, integral_prod _ hIndicator]
  simp_rw [hslice]
  rw [integral_indicator hI, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show 1-h≤1 by linarith)]
  rw [intervalIntegral.integral_const_mul]

end InwardCapMoment
#print axioms InwardCapMoment.product_cap_weighted_moment
