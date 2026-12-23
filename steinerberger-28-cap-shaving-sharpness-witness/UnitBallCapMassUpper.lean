/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unit_ball_single_cap_mass_upper (e : E) (he : ‖e‖=1)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1) :
    let T := closedBall (0:E) 1 ∩ {x : E | 1-h<⟪e,x⟫_ℝ}
    (volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1) ≤
      h*(2*Real.sqrt (2*h))^(Module.finrank ℝ E-1) := by
  dsimp only
  let T := closedBall (0:E) 1 ∩ {x : E | 1-h<⟪e,x⟫_ℝ}
  let r := Real.sqrt (2*h)
  have hr : 0≤r := Real.sqrt_nonneg _
  have hr2 : r^2=2*h := Real.sq_sqrt (by positivity)
  let L : Submodule ℝ E := ℝ ∙ e
  let J : E ≃ₗᵢ[ℝ] WithLp 2 (L × Lᗮ) := L.orthogonalDecomposition
  let F : E → L × Lᗮ := fun x => WithLp.ofLp (J x)
  have hF : MeasurePreserving F :=
    (WithLp.volume_preserving_ofLp L Lᗮ).comp J.measurePreserving
  let A : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton e he
  let P : Set L := A '' Icc (1-h) 1
  let Q : Set Lᗮ := closedBall 0 r
  have hPm : MeasurableSet P := (isCompact_Icc.image A.continuous).isClosed.measurableSet
  have hQm : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hpreP : A ⁻¹' P = Icc (1-h) 1 := Set.preimage_image_eq _ A.injective
  have hPvol : (volume : Measure L) P = ENNReal.ofReal h := by
    rw [← A.measurePreserving.map_eq,Measure.map_apply A.continuous.measurable hPm,hpreP,Real.volume_Icc]
    congr 1; ring
  have hdecomp (x : E) : ((F x).1:E)+((F x).2:E)=x := by
    have hh := J.symm_apply_apply x
    exact hh
  have hsvec (x : E) : (A.symm (F x).1) • e = ((F x).1:E) := by
    have hh := A.apply_symm_apply (F x).1
    exact congrArg Subtype.val hh
  have hpreT : T ⊆ F ⁻¹' (P ×ˢ Q) := by
    intro x hx
    let s := A.symm (F x).1
    let w : E := (F x).2
    have hwOrth : ⟪e,w⟫_ℝ=0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (F x).2.property
    have hxe : s • e+w=x := by
      change (A.symm (F x).1) • e+((F x).2:E)=x
      rw [hsvec]; exact hdecomp x
    have hinner : ⟪e,x⟫_ℝ=s := by
      rw [←hxe,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hwOrth]
      ring
    have hxN : ‖x‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1
    have hsLo : 1-h<s := by
      have hh : 1-h<⟪e,x⟫_ℝ := hx.2
      rwa [hinner] at hh
    have hsHi : s≤1 := by
      rw [←hinner]
      calc
        _≤‖e‖*‖x‖:=real_inner_le_norm _ _
        _≤1:=by rw [he,one_mul]; exact hxN
    have hs0 : 0≤s := by linarith
    have horth : ⟪s • e,w⟫_ℝ=0 := by rw [real_inner_smul_left,hwOrth,mul_zero]
    have hn := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [hxe,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,he,mul_one] at hn
    have hx2 := pow_le_pow_left₀ (norm_nonneg _) hxN 2
    have hs2 := pow_le_pow_left₀ (sub_nonneg.mpr hh1) hsLo.le 2
    have hw2 : ‖w‖^2≤2*h := by nlinarith only [hn,hx2,hs2,sq_nonneg h]
    refine ⟨?_,?_⟩
    · exact ⟨s,⟨hsLo.le,hsHi⟩,A.apply_symm_apply (F x).1⟩
    · change (F x).2∈closedBall (0:Lᗮ) r
      apply mem_closedBall.mpr
      rw [dist_zero_right]
      rw [←hr2] at hw2
      exact (sq_le_sq₀ (norm_nonneg _) hr).mp hw2
  have hpreFin : (volume : Measure E) (F ⁻¹' (P ×ˢ Q)) ≠ ∞ := by
    rw [←Measure.map_apply hF.measurable (hPm.prod hQm),hF.map_eq,Measure.volume_eq_prod,
      Measure.prod_prod,hPvol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hTmass := measureReal_mono (μ:=(volume : Measure E)) hpreT hpreFin
  have hPreMass : (volume : Measure E).real (F ⁻¹' (P ×ˢ Q)) =
      h*(volume : Measure Lᗮ).real Q := by
    change ((volume : Measure E) (F ⁻¹' (P ×ˢ Q))).toReal = _
    rw [←Measure.map_apply hF.measurable (hPm.prod hQm),hF.map_eq,
      Measure.volume_eq_prod,Measure.prod_prod,hPvol,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hh.le]
    rfl
  rw [hPreMass] at hTmass
  let U := closedBall (0:E) 1
  let U₁ := closedBall (0:L) (1/2)
  let U₂ := closedBall (0:Lᗮ) (1/2)
  have hUpre : F ⁻¹' (U₁ ×ˢ U₂) ⊆ U := by
    intro x hx
    have h1 : ‖(F x).1‖≤1/2 := by simpa only [U₁,mem_closedBall,dist_zero_right] using hx.1
    have h2 : ‖(F x).2‖≤1/2 := by simpa only [U₂,mem_closedBall,dist_zero_right] using hx.2
    have hnorm : ‖x‖≤1 := by
      rw [←hdecomp x]
      exact (norm_add_le _ _).trans (by change ‖(F x).1‖+‖(F x).2‖≤1; linarith)
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hnorm)
  have hU₁vol : (volume : Measure L).real U₁=1 := by
    change ((volume : Measure L) (closedBall (0:L) (1/2))).toReal=_
    rw [←A.measurePreserving.map_eq,Measure.map_apply A.continuous.measurable
      isClosed_closedBall.measurableSet]
    have hpre : A ⁻¹' closedBall (0:L) (1/2) = closedBall (0:ℝ) (1/2) := by
      ext x; simp [Metric.mem_closedBall,dist_zero_right]
    rw [hpre,Real.volume_closedBall]
    norm_num
  have hUprod : (volume : Measure E) (F ⁻¹' (U₁ ×ˢ U₂)) =
      (volume : Measure L) U₁ * (volume : Measure Lᗮ) U₂ := by
    rw [←Measure.map_apply hF.measurable
      (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet),hF.map_eq,
      Measure.volume_eq_prod,Measure.prod_prod]
  have hUmass := measureReal_mono (μ:=(volume : Measure E)) hUpre measure_closedBall_lt_top.ne
  have hUmassEq : (volume : Measure E).real (F ⁻¹' (U₁ ×ˢ U₂)) =
      (volume : Measure Lᗮ).real U₂ := by
    change ((volume : Measure E) (F ⁻¹' (U₁ ×ˢ U₂))).toReal = _
    rw [hUprod,ENNReal.toReal_mul]
    change (volume : Measure L).real U₁ * (volume : Measure Lᗮ).real U₂ = _
    rw [hU₁vol,one_mul]
  rw [hUmassEq] at hUmass
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hperp : Module.finrank ℝ Lᗮ=Module.finrank ℝ E-1 := by
    have h := L.finrank_add_finrank_orthogonal
    omega
  have hScale : (volume : Measure Lᗮ).real Q =
      (2*r)^(Module.finrank ℝ E-1)*(volume : Measure Lᗮ).real U₂ := by
    unfold Q U₂
    rw [Measure.addHaar_real_closedBall' (volume : Measure Lᗮ) 0 hr,hperp,
      Measure.addHaar_real_closedBall' (volume : Measure Lᗮ) 0 (by norm_num : (0:ℝ)≤1/2),hperp]
    rw [mul_pow,div_pow,one_pow]
    field_simp [pow_ne_zero (Module.finrank ℝ E-1) (by norm_num : (2:ℝ)≠0)]
  rw [hScale] at hTmass
  have hUpos : 0<(volume : Measure E).real U :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  change (volume : Measure E).real T/(volume : Measure E).real U≤h*(2*r)^(Module.finrank ℝ E-1)
  apply (div_le_iff₀ hUpos).mpr
  have hcoef : 0≤h*(2*r)^(Module.finrank ℝ E-1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hUmass hcoef
  nlinarith only [hTmass,hmul]

#print axioms unit_ball_single_cap_mass_upper
end ConvexDistancePolar
