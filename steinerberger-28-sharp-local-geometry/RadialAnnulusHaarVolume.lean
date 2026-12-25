/- SPDX-License-Identifier: MIT -/
import RadialAnnulusClamp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem radialAnnulus_eq_closedBall_sdiff_ball (a b:ℝ) :
    radialAnnulus (F:=F) a b=closedBall (0:F) b\ball 0 a := by
  ext x
  simp only [radialAnnulus,mem_ofPred_eq,mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
  exact and_comm

/-- Exact normalized actual Haar volume of the closed radial annulus.
The inner open ball is subtracted, so the boundary convention is exact. -/
theorem radialAnnulus_normalized_haar_volume [Nontrivial F]
    {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    (volume:Measure F).real (radialAnnulus a b) /
      (volume:Measure F).real (closedBall (0:F) 1) =
      b^(Module.finrank ℝ F)-a^(Module.finrank ℝ F) := by
  let V := (volume:Measure F).real (closedBall (0:F) 1)
  have hV : 0<V := ENNReal.toReal_pos (measure_closedBall_pos volume (0:F) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hsub : ball (0:F) a⊆closedBall 0 b :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hab)
  rw [radialAnnulus_eq_closedBall_sdiff_ball,
    measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
    ←Measure.addHaar_real_closedBall_eq_addHaar_real_ball (volume:Measure F) (0:F) a,
    Measure.addHaar_real_closedBall' (volume:Measure F) (0:F) ha,
    Measure.addHaar_real_closedBall' (volume:Measure F) (0:F) (ha.trans hab)]
  change (b^(Module.finrank ℝ F)*V-a^(Module.finrank ℝ F)*V)/V=_
  rw [←sub_mul,mul_div_cancel_right₀ _ hV.ne']

omit [MeasurableSpace F] [BorelSpace F] in
/-- The genuine moving transverse space has dimension exactly d−1. -/
theorem transverse_finrank_sub_one (e:F) (he:‖e‖=1) :
    Module.finrank ℝ (ℝ∙e)ᗮ=Module.finrank ℝ F-1 := by
  have he0 : e≠0 := by intro h; simp [h] at he
  have hL : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
  have h := (ℝ∙e).finrank_add_finrank_orthogonal
  omega

theorem transverse_radialAnnulus_normalized_haar_volume
    (e:F) (he:‖e‖=1) (hd:2≤Module.finrank ℝ F)
    {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    (volume:Measure (ℝ∙e)ᗮ).real (radialAnnulus a b) /
      (volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) =
      b^(Module.finrank ℝ F-1)-a^(Module.finrank ℝ F-1) := by
  have hdim := transverse_finrank_sub_one e he
  have hpos : 0<Module.finrank ℝ (ℝ∙e)ᗮ := by omega
  let _ : Nontrivial (ℝ∙e)ᗮ := Module.nontrivial_of_finrank_pos hpos
  rw [radialAnnulus_normalized_haar_volume ha hab,hdim]

/-- Real measure is monotone on subsets of a finite annulus, even when the
intermediate sets have not been shown measurable. -/
theorem radialAnnulus_measureReal_mono_left {a b:ℝ} {S:Set F}
    (hS:S⊆radialAnnulus a b) :
    (volume:Measure F).real S≤(volume:Measure F).real (radialAnnulus a b) := by
  have hb : (volume:Measure F) (radialAnnulus a b)≠∞ := by
    rw [radialAnnulus_eq_closedBall_sdiff_ball]
    exact measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  exact measureReal_mono hS hb

theorem radialAnnulus_measureReal_mono_of_sandwich
    {ai bi ao bo:ℝ} {S:Set F}
    (hin:radialAnnulus ai bi⊆S) (hout:S⊆radialAnnulus ao bo) :
    (volume:Measure F).real (radialAnnulus ai bi)≤(volume:Measure F).real S ∧
    (volume:Measure F).real S≤(volume:Measure F).real (radialAnnulus ao bo) := by
  have ho : (volume:Measure F) (radialAnnulus ao bo)≠∞ := by
    rw [radialAnnulus_eq_closedBall_sdiff_ball]
    exact measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  exact ⟨measureReal_mono hin (measure_ne_top_of_subset hout ho),radialAnnulus_measureReal_mono_left hout⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.radialAnnulus_normalized_haar_volume
#print axioms OutwardTopGraph.transverse_radialAnnulus_normalized_haar_volume
#print axioms OutwardTopGraph.radialAnnulus_measureReal_mono_of_sandwich
