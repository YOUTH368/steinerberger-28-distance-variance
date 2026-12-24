/- SPDX-License-Identifier: MIT -/
import OutwardNearApexCylinder
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A near-attaining apex forces a strictly positive leading radial
defect in its own actual radius-4√h patch. -/
theorem near_apex_product_patch_moment_lower
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    {h r:ℝ} (hh:0<h) (hsmall:h≤1/64)
    (hr:1+h/2≤r)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(r,(0:E))∈K) :
    h^(((Module.finrank ℝ E:ℝ)+4)/2)*
      ((volume:Measure E).real (closedBall (0:E) 1)/(128*(8:ℝ)^Module.finrank ℝ E)) ≤
    ∫ x:ℝ×E in localProductPatch K h, |x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)) := by
  let C := nearApexCylinder E h
  let S := localProductPatch K h
  let μ := (volume:Measure ℝ).prod (volume:Measure E)
  let w : ℝ×E→ℝ := fun x=>|x.1^2+‖x.2‖^2-1|
  let m := Module.finrank ℝ E
  let W := (volume:Measure E).real (closedBall (0:E) 1)
  have hCsub : C⊆S := near_apex_cylinder_subset_patch K hcv hh hsmall hr hinner hapex
  have hCm : MeasurableSet C := measurableSet_Icc.prod isClosed_closedBall.measurableSet
  have hB : MeasurableSet (ballSquared (E:=E) 1) :=
    (isClosed_le (show Continuous (fun p:ℝ×E=>p.1^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hS : MeasurableSet S := by
    unfold S localProductPatch
    exact ((hc.isClosed.measurableSet.diff hB).union (hB.diff hc.isClosed.measurableSet)).inter
      (isClosed_le (show Continuous (fun p:ℝ×E=>(p.1-1)^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hOuter : S⊆ballSquared (1+h) := by
    intro x hx
    rcases hx.1 with hK|hK
    · exact houter hK.1
    · have hB := hK.1
      change x.1^2+‖x.2‖^2≤(1:ℝ)^2 at hB
      change x.1^2+‖x.2‖^2≤(1+h)^2
      nlinarith
  have hsub : S⊆Icc (-(1+h)) (1+h) ×ˢ closedBall (0:E) (1+h) := by
    intro x hx
    have hn := hOuter hx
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
  have hwc : Continuous w := by unfold w; fun_prop
  have hw : IntegrableOn w S μ := by
    apply Integrable.of_bound hwc.aestronglyMeasurable ((1+h)^2+1)
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs,show w x=|x.1^2+‖x.2‖^2-1| from rfl,abs_abs,abs_le]
    have hn := hOuter hx
    change x.1^2+‖x.2‖^2≤(1+h)^2 at hn
    constructor <;> nlinarith
  have hCfin : μ C≠∞ := measure_ne_top_of_subset hCsub hfin
  have hCompare : (h/8)*μ.real C≤∫ x:ℝ×E in S,w x ∂μ := by
    calc
      (h/8)*μ.real C=∫ _x:ℝ×E in C,h/8 ∂μ := by rw [setIntegral_const]; ring
      _≤∫ x:ℝ×E in C,w x ∂μ := by
        apply setIntegral_mono_on (integrableOn_const hCfin) (hw.mono_set hCsub) hCm
        intro x hx
        exact near_apex_cylinder_radial_lower x hx
      _≤∫ x:ℝ×E in S,w x ∂μ :=
        setIntegral_mono_set hw (ae_of_all _ fun x=>abs_nonneg _) (Eventually.of_forall hCsub)
  have hRad : 0≤Real.sqrt h/8 := by positivity
  have hVolC : μ.real C=(h/16)*((Real.sqrt h/8)^m*W) := by
    unfold C nearApexCylinder μ Measure.real
    rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤(1+h/8)-(1+h/16))]
    change (1+h/8-(1+h/16))*(volume:Measure E).real (closedBall (0:E) (Real.sqrt h/8)) = _
    rw [Measure.addHaar_real_closedBall' volume (0:E) hRad]
    unfold W m
    ring
  have hpow : h^2*(Real.sqrt h)^m=h^(((m:ℝ)+4)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (h^(1/2:ℝ)) m,←Real.rpow_mul hh.le]
    rw [←Real.rpow_natCast h 2,←Real.rpow_add hh]
    congr 1
    norm_num
    ring
  have hEq : (h/8)*μ.real C=h^(((m:ℝ)+4)/2)*(W/(128*(8:ℝ)^m)) := by
    rw [hVolC,←hpow,div_pow]
    ring
  rw [hEq] at hCompare
  exact hCompare

end OutwardTopGraph
#print axioms OutwardTopGraph.near_apex_product_patch_moment_lower
