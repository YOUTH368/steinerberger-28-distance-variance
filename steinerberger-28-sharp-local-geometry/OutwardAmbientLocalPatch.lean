/- SPDX-License-Identifier: MIT -/
import OutwardLocalPatch
import OutwardCanonicalAxis
import OutwardActualSharpMomentLower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
open ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The localized region in genuine ambient coordinates, not abstract
ray data: full symmetric difference intersected with the ball of
radius 4√h around the specified unit direction. -/
def localAmbientPatch (K:Set E) (e:E) (h:ℝ) : Set E :=
  ((K\closedBall 0 1)∪(closedBall 0 1\K))∩closedBall e (4*Real.sqrt h)

/-- Normalized weighted moment of the actual localized patch. -/
def localAmbientPatchMoment (K:Set E) (e:E) (h:ℝ) : ℝ :=
  (∫ x:E in localAmbientPatch K e h,|‖x‖^2-1|) /
    ((volume:Measure E).real (closedBall (0:E) 1)*h^(((Module.finrank ℝ E:ℝ)+3)/2))

/-- Exact identity between ambient and product Haar local patch moments
under the fixed actual orthogonal axis coordinates. -/
theorem local_patch_transport (K:Set E) (hK:IsClosed K) (e:E) (he:‖e‖=1) {h:ℝ} (hh:0≤h) :
    (∫ x:E in localAmbientPatch K e h,|‖x‖^2-1|) =
      ∫ p:ℝ×(ℝ∙e)ᗮ in localProductPatch (axisProductBody K e he) h,
        |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure (ℝ∙e)ᗮ)) := by
  let P := (ℝ∙e)ᗮ
  let F := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  let S := localProductPatch Kp h
  let f : ℝ×P→ℝ := fun x=>|x.1^2+‖x.2‖^2-1|
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have hKp : IsClosed Kp := by
    have hEq : Kp=F.symm ⁻¹' K := by
      ext p
      change p∈F '' K ↔ F.symm p∈K
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa only [F.symm_apply_apply] using hx
      · intro hp
        exact ⟨F.symm p,hp,F.apply_symm_apply p⟩
    rw [hEq]
    exact hK.preimage F.symm.toLinearMap.continuous_of_finiteDimensional
  have hB : MeasurableSet (ballSquared (E:=P) 1) :=
    (isClosed_le (show Continuous (fun p:ℝ×P=>p.1^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hS : MeasurableSet S := by
    unfold S localProductPatch
    exact ((hKp.measurableSet.diff hB).union (hB.diff hKp.measurableSet)).inter
      (isClosed_le (show Continuous (fun p:ℝ×P=>(p.1-1)^2+‖p.2‖^2) by fun_prop) continuous_const).measurableSet
  have hPreK : F ⁻¹' Kp=K := Set.preimage_image_eq _ F.injective
  have hPreB : F ⁻¹' ballSquared 1=closedBall (0:E) 1 := by
    ext x
    change (F x).1^2+‖(F x).2‖^2≤(1:ℝ)^2 ↔ x∈closedBall 0 1
    rw [hN,mem_closedBall,dist_zero_right]
    exact sq_le_sq₀ (norm_nonneg _) zero_le_one
  have hPreLoc : F ⁻¹' {p:ℝ×P | (p.1-1)^2+‖p.2‖^2≤16*h}=closedBall e (4*Real.sqrt h) := by
    ext x
    change ((F x).1-1)^2 + ‖(F x).2‖^2 ≤16*h ↔ x∈closedBall e (4*Real.sqrt h)
    have H := hN (x-e)
    rw [map_sub,hFe] at H
    change ((F x).1-1)^2+‖(F x).2-0‖^2=‖x-e‖^2 at H
    rw [sub_zero] at H
    rw [H,mem_closedBall,dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) (by positivity)]
    rw [mul_pow,Real.sq_sqrt hh]
    norm_num
  have hPre : F ⁻¹' S=localAmbientPatch K e h := by
    unfold S localProductPatch localAmbientPatch
    rw [preimage_inter,preimage_union,preimage_sdiff,preimage_sdiff,hPreK,hPreB,hPreLoc]
  have hf : AEStronglyMeasurable f ((volume:Measure E).map F) := by
    apply Continuous.aestronglyMeasurable
    unfold f
    fun_prop
  have hmap := setIntegral_map (μ:=(volume:Measure E)) hS hf hF.measurable.aemeasurable
  rw [hF.map_eq,hPre] at hmap
  have hEq (x:E) : f (F x)=|‖x‖^2-1| := by unfold f; rw [hN]
  simp_rw [hEq] at hmap
  exact hmap.symm

/-- Every actual attaining outward apex consumes the entire sharp
leading radial-moment budget inside its radius-4√h local patch. -/
theorem actual_local_patch_moment_lower
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner:closedBall (0:E) (1-h)⊆K)
    (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    outwardSharpMomentCoefficient e-h*outwardMomentErrorCoefficient e≤
      localAmbientPatchMoment K e h := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ Lᗮ
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let Kp := axisProductBody K e he
  let I := ∫ x:E in localAmbientPatch K e h,|‖x‖^2-1|
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
  have hTle : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
  have hh1 : h≤1/2 := by linarith
  have hsafe : h*T^2<(1-h)^2 := by
    have hmul := mul_le_mul_of_nonneg_left hTle hh.le
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤63/64)
      (show (63:ℝ)/64≤1-h by linarith) 2
    linarith
  have herr : h*(1+2*T^2)≤1/2 := by
    have hmul := mul_le_mul_of_nonneg_left (show 1+2*T^2≤9 by linarith) hh.le
    linarith
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have h := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
  have hm2 : (m:ℝ)+2=d+1 := by linarith
  have hm4 : (m:ℝ)+4=d+3 := by linarith
  have hcal : T^2/2=ConeCalibration.b (m:ℝ) := by
    rw [hT2]; unfold ConeCalibration.b
    have hm3 : (m:ℝ)+3=d+2 := by linarith
    rw [hmc,hm3]; ring
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,_⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hRaw := local_product_patch_calibrated_lower Kp hcP hcvP hm hh hhsmall hT hTle hsafe herr hcal hiP hoP hapP
  change _ ≤ ∫ p:ℝ×Lᗮ in localProductPatch (axisProductBody K e he) h,
      |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)) at hRaw
  rw [←local_patch_transport K hc.isClosed e he hh.le] at hRaw
  change h^(((m:ℝ)+4)/2)*(W*(8*T^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))-
      (6*h*(1+2*T^2)^3)*T^m*W)≤I at hRaw
  rw [hmc,hm2,hm4] at hRaw
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change outwardSharpMomentCoefficient e-h*outwardMomentErrorCoefficient e≤I/(A*P)
  apply (le_div_iff₀ (mul_pos hA hP)).2
  have heq : (outwardSharpMomentCoefficient e-h*outwardMomentErrorCoefficient e)*(A*P)=
      P*(W*(8*T^m/(d^2*(d+1)*(d+3)))-(6*h*(1+2*T^2)^3)*T^m*W) := by
    unfold outwardSharpMomentCoefficient outwardMomentErrorCoefficient outwardVolumeRatio
    change (W/A*(8*T^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))-
      h*(6*(1+2*T^2)^3*T^(Module.finrank ℝ E-1)*(W/A)))*(A*P)=_
    rw [←hmn]
    field_simp
  rw [heq]
  exact hRaw

end OutwardTopGraph
#print axioms OutwardTopGraph.local_patch_transport
#print axioms OutwardTopGraph.actual_local_patch_moment_lower
