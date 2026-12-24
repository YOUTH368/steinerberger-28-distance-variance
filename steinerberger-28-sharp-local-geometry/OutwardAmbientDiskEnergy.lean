/- SPDX-License-Identifier: MIT -/
import OutwardAmbientResidual
import OutwardHorizontalEnergy
import SharpAsymptoticProfileUniform
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
open ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual normalized outward top energy on an arbitrary fixed transverse
disk, not necessarily the calibrated radius. -/
def axisTopDiskEnergy (K:Set E) (e:E) (he:‖e‖=1) (h R:ℝ) : ℝ :=
  (∫ x:(ℝ∙e)ᗮ in closedBall 0 R,normalizedTopEnergy (axisProductBody K e he) h x) /
    (volume:Measure E).real (closedBall (0:E) 1)

/-- Actual normalized outward top energy on an annulus in transverse
coordinates. This measures squared deviation from the sphere profile. -/
def axisTopAnnulusEnergy (K:Set E) (e:E) (he:‖e‖=1) (h T R:ℝ) : ℝ :=
  (∫ x:(ℝ∙e)ᗮ in (closedBall 0 R\closedBall 0 T),
    normalizedTopEnergy (axisProductBody K e he) h x) /
    (volume:Measure E).real (closedBall (0:E) 1)

def diskEnergyError (e:E) (R:ℝ) : ℝ :=
  6*(1+2*R^2)^3*R^(Module.finrank ℝ E-1)*outwardVolumeRatio e

/-- An arbitrary larger disk's actual energy is controlled by the total
weighted symmetric difference, with explicit O(h) error. -/
theorem actual_axis_disk_energy_upper
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) (he:‖e‖=1) {h R:ℝ} (hh:0<h) (hh1:h≤1/2) (hR:0<R)
    (hsafe:h*R^2<(1-h)^2) (herr:h*(1+2*R^2)≤1/2)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    axisTopDiskEnergy K e he h R-h*diskEnergyError e R≤
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-
        (∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let m := Module.finrank ℝ Lᗮ
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let Kp := axisProductBody K e he
  let I := ∫ x:Lᗮ in closedBall 0 R,normalizedTopEnergy Kp h x
  let G := (∫ x:E,‖x‖^2 ∂normalizedVolume K)-
    (∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1))
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have H := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  have hm4 : (m:ℝ)+4=d+3 := by
    have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
    linarith
  let _ : Nontrivial Lᗮ := Module.nontrivial_of_finrank_pos hm
  obtain ⟨θ,hθ⟩ := exists_norm_eq (E:=Lᗮ) (show (0:ℝ)≤1 by norm_num)
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,hEq⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hRaw := product_defect_ge_horizontal_profile Kp hcP hcvP hh hh1 hsafe herr hiP hoP hapP θ hθ
  rw [horizontal_energy_dilation Kp hcP hcvP hh hh1 hR.le hsafe hiP] at hRaw
  change (∫ x:E in (K\closedBall 0 1)∪(closedBall 0 1\K),|‖x‖^2-1|)=
    ∫ x:ℝ×Lᗮ in (Kp\ballSquared 1)∪(ballSquared 1\Kp),|x.1^2+‖x.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure Lᗮ)) at hEq
  rw [←hEq,weighted_symmdiff_eq_normalized_defect K hc.isClosed.measurableSet hc.isBounded hV] at hRaw
  change h^(((m:ℝ)+4)/2)*(I-(6*h*(1+2*R^2)^3)*R^m*W)≤A*G at hRaw
  rw [hm4] at hRaw
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change I/A-h*(6*(1+2*R^2)^3*R^(Module.finrank ℝ E-1)*(W/A))≤G/P
  rw [←hmn]
  apply (le_div_iff₀ hP).2
  apply le_of_mul_le_mul_left _ hA
  have heq : A*((I/A-h*(6*(1+2*R^2)^3*R^m*(W/A)))*P)=P*(I-(6*h*(1+2*R^2)^3)*R^m*W) := by
    field_simp
  rw [heq]
  exact hRaw

/-- Inner calibrated disk energy by itself is at least the sharp
coefficient, independent of the body's actual moment excess. -/
theorem actual_axis_calibrated_disk_energy_lower
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hh1:h≤1/2)
    (hsafe:h*(calibratedRadius (Module.finrank ℝ E:ℝ))^2<(1-h)^2)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    outwardSharpMomentCoefficient e + axisTopResidual K e he h ≤
      axisTopDiskEnergy K e he h (calibratedRadius (Module.finrank ℝ E:ℝ)) := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let m := Module.finrank ℝ Lᗮ
  let T := calibratedRadius d
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
  let Kp := axisProductBody K e he
  let I := ∫ x:Lᗮ in closedBall 0 T,normalizedTopEnergy Kp h x
  let R := ∫ x:Lᗮ in closedBall 0 T,normalizedTopResidual Kp h T x
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have H := L.finrank_add_finrank_orthogonal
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
  have hE := actual_angular_top_energy_residual_lower Kp hcP hcvP hm hh hh1 hT hsafe hcal hiP hoP hapP
  change W*(8*T^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))+R≤I at hE
  rw [hmc,hm2,hm4] at hE
  change W/A*(8*T^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))+R/A≤I/A
  rw [←hmn]
  calc
    _ = (W*(8*T^m/(d^2*(d+1)*(d+3)))+R)/A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hE hA.le

/-- Exact decomposition of larger disk energy into inner disk and annular
energy. -/
theorem axis_disk_energy_split
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (e:E) (he:‖e‖=1)
    {h T R:ℝ} (hh:0<h) (hh1:h≤1/2) (hTR:T≤R)
    (hsafe:h*R^2<(1-h)^2)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    axisTopAnnulusEnergy K e he h T R =
      axisTopDiskEnergy K e he h R-axisTopDiskEnergy K e he h T := by
  let L : Submodule ℝ E := ℝ∙e
  let Kp := axisProductBody K e he
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,_,_,_⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hInt : IntegrableOn (normalizedTopEnergy Kp h) (closedBall 0 R) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (normalizedTopEnergy_continuousOn Kp hcP hcvP hh hh1 hsafe hiP)
  have h := setIntegral_sdiff (isClosed_closedBall.measurableSet) hInt (closedBall_subset_closedBall hTR)
  unfold axisTopAnnulusEnergy axisTopDiskEnergy
  rw [h,sub_div]

end OutwardTopGraph
#print axioms OutwardTopGraph.actual_axis_disk_energy_upper
#print axioms OutwardTopGraph.actual_axis_calibrated_disk_energy_lower
#print axioms OutwardTopGraph.axis_disk_energy_split
