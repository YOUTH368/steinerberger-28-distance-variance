/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A measurable cylinder contained in a finite-volume set has the
stated lower bound on relative Haar mass. The axial direction is unit
and the transverse coordinates range over its orthogonal ball.
The unit ball is contained in the orthogonal product of two unit balls,
giving a universal ratio bound without any dimension-specific ball
volume formula. -/
theorem axial_cylinder_relative_mass_le (T : Set E)
    (hTfin : (volume : Measure E) T ≠ ∞)
    (e : E) (he : ‖e‖=1)
    (a b r : ℝ) (hab : a≤b) (hr : 0≤r)
    (hsub : ∀ s∈Icc a b, ∀ w:E, ⟪e,w⟫_ℝ=0 → ‖w‖≤r → s • e+w∈T) :
    (b-a)*r^(Module.finrank ℝ E-1)/2 ≤
      (volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1) := by
  let L : Submodule ℝ E := ℝ ∙ e
  let J : E ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) := L.orthogonalDecomposition
  let F : E → L × Lᗮ := fun x => WithLp.ofLp (J x)
  have hF : MeasurePreserving F :=
    (WithLp.volume_preserving_ofLp L Lᗮ).comp J.measurePreserving
  let A : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  let P : Set L := A '' Icc a b
  let Q : Set Lᗮ := closedBall 0 r
  have hPm : MeasurableSet P := (isCompact_Icc.image A.continuous).isClosed.measurableSet
  have hQm : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hpreP : A ⁻¹' P = Icc a b := Set.preimage_image_eq _ A.injective
  have hPvol : (volume : Measure L) P = ENNReal.ofReal (b-a) := by
    rw [← A.measurePreserving.map_eq,Measure.map_apply A.continuous.measurable hPm,hpreP,Real.volume_Icc]
  have hdecomp (x : E) : ((F x).1:E)+((F x).2:E)=x := by
    have hh := J.symm_apply_apply x
    exact hh
  have hpreT : F ⁻¹' (P ×ˢ Q) ⊆ T := by
    intro x hx
    obtain ⟨s,hs,hAs⟩ := hx.1
    let w : E := (F x).2
    have hwOrth : ⟪e,w⟫_ℝ=0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F x).2.property
    have hwN : ‖w‖≤r := by
      change ‖(F x).2‖ ≤ r
      simpa only [Q,Metric.mem_closedBall,dist_zero_right] using hx.2
    have hAs' : (s • e : E) = ((F x).1:E) := by
      have h := congrArg Subtype.val hAs
      exact h
    rw [← hdecomp x,← hAs']
    exact hsub s hs w hwOrth hwN
  have hTmass := measureReal_mono (μ:=(volume : Measure E)) hpreT hTfin
  have hPreMass : (volume : Measure E).real (F ⁻¹' (P ×ˢ Q)) =
      (b-a)*(volume : Measure Lᗮ).real Q := by
    change ((volume : Measure E) (F ⁻¹' (P ×ˢ Q))).toReal = _
    rw [← Measure.map_apply hF.measurable (hPm.prod hQm),hF.map_eq,
        Measure.volume_eq_prod,Measure.prod_prod,hPvol,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rfl
  rw [hPreMass] at hTmass
  let U := closedBall (0:E) 1
  let U₁ := closedBall (0:L) 1
  let U₂ := closedBall (0:Lᗮ) 1
  have hUpre : U ⊆ F ⁻¹' (U₁ ×ˢ U₂) := by
    intro x hx
    have hxN : ‖x‖≤1 := by simpa only [U,Metric.mem_closedBall,dist_zero_right] using hx
    have hN : ‖J x‖≤1 := by rw [J.norm_map]; exact hxN
    have h1 : ‖(F x).1‖ ≤ 1 := (WithLp.norm_fst_le L (J x)).trans hN
    have h2 : ‖(F x).2‖ ≤ 1 := (WithLp.norm_snd_le L (J x)).trans hN
    exact ⟨by simpa only [U₁,Metric.mem_closedBall,dist_zero_right] using h1,
      by simpa only [U₂,Metric.mem_closedBall,dist_zero_right] using h2⟩
  have hU₁vol : (volume : Measure L).real U₁=2 := by
    change ((volume : Measure L) (closedBall (0:L) 1)).toReal=_
    rw [← A.measurePreserving.map_eq,Measure.map_apply A.continuous.measurable
      isClosed_closedBall.measurableSet]
    have hpre : A ⁻¹' closedBall (0:L) 1 = closedBall (0:ℝ) 1 := by
      ext x
      simp [Metric.mem_closedBall,dist_zero_right]
    rw [hpre,Real.volume_closedBall]
    norm_num
  have hUprod : (volume : Measure E) (F ⁻¹' (U₁ ×ˢ U₂)) =
      (volume : Measure L) U₁ * (volume : Measure Lᗮ) U₂ := by
    rw [← Measure.map_apply hF.measurable
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet),hF.map_eq,
      Measure.volume_eq_prod,Measure.prod_prod]
  have hUfin : (volume : Measure E) (F ⁻¹' (U₁ ×ˢ U₂)) ≠ ∞ := by
    rw [hUprod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have hUmass := measureReal_mono (μ:=(volume : Measure E)) hUpre hUfin
  have hUmassEq : (volume : Measure E).real (F ⁻¹' (U₁ ×ˢ U₂)) =
      2*(volume : Measure Lᗮ).real U₂ := by
    change ((volume : Measure E) (F ⁻¹' (U₁ ×ˢ U₂))).toReal = _
    rw [hUprod,ENNReal.toReal_mul]
    change (volume : Measure L).real U₁ * (volume : Measure Lᗮ).real U₂ = _
    rw [hU₁vol]
  rw [hUmassEq] at hUmass
  have he0 : e ≠ 0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : Module.finrank ℝ Lᗮ = Module.finrank ℝ E-1 := by
    have h := L.finrank_add_finrank_orthogonal
    omega
  have hScale : (volume : Measure Lᗮ).real Q =
      r^(Module.finrank ℝ E-1)*(volume : Measure Lᗮ).real U₂ := by
    unfold Q U₂
    rw [Measure.addHaar_real_closedBall' (volume : Measure Lᗮ) 0 hr,hperp]
  rw [hScale] at hTmass
  have hUpos : 0<(volume : Measure E).real U :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  apply (le_div_iff₀ hUpos).mpr
  have hcoef : 0≤(b-a)*r^(Module.finrank ℝ E-1)/2 := by positivity
  have hh := mul_le_mul_of_nonneg_left hUmass hcoef
  nlinarith only [hh,hTmass]

#print axioms axial_cylinder_relative_mass_le
end ConvexDistancePolar
