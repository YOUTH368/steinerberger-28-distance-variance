/- SPDX-License-Identifier: MIT -/
import RadialAnnulusClamp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace SharpMomentGeometry
open OutwardTopGraph
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- Truncated positive-axis cone with closed annular slope window.
The axial interval excludes zero, so the vertex is not part of the set. -/
def slopeAnnulus (L a b:ℝ) : Set (ℝ×F) :=
  {p|p.1∈Ioc 0 L ∧ p.1*a≤‖p.2‖ ∧ ‖p.2‖≤p.1*b}

omit [Nontrivial F] in
theorem measurableSet_slopeAnnulus (L a b:ℝ) :
    MeasurableSet (slopeAnnulus (F:=F) L a b) := by
  have h1 : MeasurableSet {p:ℝ×F|p.1∈Ioc 0 L} := measurable_fst measurableSet_Ioc
  have h2 : IsClosed {p:ℝ×F|p.1*a≤‖p.2‖} :=
    isClosed_le (show Continuous (fun p:ℝ×F=>p.1*a) by fun_prop) (continuous_norm.comp continuous_snd)
  have h3 : IsClosed {p:ℝ×F|‖p.2‖≤p.1*b} :=
    isClosed_le (continuous_norm.comp continuous_snd) (show Continuous (fun p:ℝ×F=>p.1*b) by fun_prop)
  exact h1.inter (h2.measurableSet.inter h3.measurableSet)

/-- Exact real Haar volume of a closed radial annulus, including the
zero-inner-radius case, in a nontrivial finite-dimensional real space. -/
theorem radialAnnulus_real_volume {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    (volume:Measure F).real (radialAnnulus a b) =
      (b^Module.finrank ℝ F-a^Module.finrank ℝ F)*
        (volume:Measure F).real (closedBall 0 1) := by
  have hset : radialAnnulus (F:=F) a b=closedBall 0 b \ ball 0 a := by
    ext x
    simp only [radialAnnulus,mem_ofPred_eq,mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact and_comm
  rw [hset, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hab))
    measurableSet_ball measure_closedBall_lt_top.ne,
    ←Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume,
    Measure.addHaar_real_closedBall' volume _ (ha.trans hab),
    Measure.addHaar_real_closedBall' volume _ ha]
  ring

/-- Fubini's exact formula for the truncated annular cone. It concerns
the product Haar volume in orthogonal coordinates, not sphere surface
area. -/
theorem slopeAnnulus_volume {L a b:ℝ} (hL:0≤L) (ha:0≤a) (hab:a≤b) :
    ((volume:Measure ℝ).prod (volume:Measure F)) (slopeAnnulus L a b) =
      ENNReal.ofReal ((L^(Module.finrank ℝ F+1)/(Module.finrank ℝ F+1))*
        (b^Module.finrank ℝ F-a^Module.finrank ℝ F)*
        (volume:Measure F).real (closedBall 0 1)) := by
  let m := Module.finrank ℝ F
  let w := (volume:Measure F).real (closedBall 0 1)
  let c := (b^m-a^m)*w
  have hc : 0≤c := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) ENNReal.toReal_nonneg
  have hSlice : ∀ z:ℝ, (volume:Measure F) (Prod.mk z ⁻¹' slopeAnnulus L a b) =
      (Ioc 0 L).indicator (fun t=>ENNReal.ofReal (t^m*c)) z := by
    intro z
    by_cases hz:z∈Ioc 0 L
    · have hz0 : 0≤z := hz.1.le
      rw [indicator_of_mem hz]
      have hs : Prod.mk z ⁻¹' slopeAnnulus (F:=F) L a b=radialAnnulus (z*a) (z*b) := by
        ext x
        change (z∈Ioc 0 L ∧ z*a≤‖x‖ ∧ ‖x‖≤z*b) ↔ _
        simp [hz,radialAnnulus]
      rw [hs]
      have hsub : radialAnnulus (F:=F) (z*a) (z*b)⊆closedBall 0 (z*b) := by
        intro x hx
        rw [mem_closedBall,dist_zero_right]
        exact hx.2
      have hfin : (volume:Measure F) (radialAnnulus (z*a) (z*b))≠∞ :=
        measure_ne_top_of_subset hsub measure_closedBall_lt_top.ne
      rw [←ENNReal.ofReal_toReal hfin]
      congr 1
      change (volume:Measure F).real (radialAnnulus (z*a) (z*b))=z^m*c
      rw [radialAnnulus_real_volume (mul_nonneg hz0 ha) (mul_le_mul_of_nonneg_left hab hz0)]
      unfold m c w
      rw [mul_pow,mul_pow]
      ring
    · have hs : Prod.mk z ⁻¹' slopeAnnulus (F:=F) L a b=∅ := by
        ext x
        change (z∈Ioc 0 L ∧ z*a≤‖x‖ ∧ ‖x‖≤z*b) ↔ x∈(∅:Set F)
        simp [hz]
      rw [hs,measure_empty,indicator_of_notMem hz]
  rw [Measure.prod_apply (measurableSet_slopeAnnulus L a b)]
  simp_rw [hSlice]
  rw [lintegral_indicator measurableSet_Ioc]
  have hI : Integrable (fun t:ℝ=>t^m*c) (volume.restrict (Ioc 0 L)) :=
    ((((continuous_id.pow m).intervalIntegrable 0 L)).1).mul_const c
  have hnn : 0≤ᵐ[volume.restrict (Ioc 0 L)] (fun t:ℝ=>t^m*c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) hc
  rw [←ofReal_integral_eq_lintegral_ofReal hI hnn,
    integral_mul_const,←intervalIntegral.integral_of_le hL,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero]
  congr 1
  unfold m c w
  ring

end SharpMomentGeometry
#print axioms SharpMomentGeometry.measurableSet_slopeAnnulus
#print axioms SharpMomentGeometry.radialAnnulus_real_volume
#print axioms SharpMomentGeometry.slopeAnnulus_volume
