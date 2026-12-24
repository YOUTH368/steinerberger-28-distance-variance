/- SPDX-License-Identifier: MIT -/
import OutwardAmbientMomentLower
import OutwardHorizontalEnergy
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def calibratedRadius (d : ℝ) : ℝ := Real.sqrt (2*(d+2)/d)

def outwardVolumeRatio (e : E) : ℝ :=
  (volume : Measure (ℝ ∙ e)ᗮ).real (closedBall 0 1) /
    (volume : Measure E).real (closedBall (0:E) 1)

/-- Exact candidate moment coefficient in the outward branch at the calibrated
radius. The natural exponent m=d−1 is used to avoid ambiguity at 0. -/
def outwardSharpMomentCoefficient (e:E) : ℝ :=
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  outwardVolumeRatio e * (8*T^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))

def outwardMomentErrorCoefficient (e:E) : ℝ :=
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  6*(1+2*T^2)^3*T^(Module.finrank ℝ E-1)*outwardVolumeRatio e

/-- Actual outward-apex sharp moment lower bound, with explicit local error.
The assumptions are just compact convex geometry, equal unit-ball volume,
the Hausdorff annulus bounds, and an attaining outward apex. No analytic
profile, polar integration or scalar calibration premise remains. -/
theorem actual_outward_sharp_moment_lower (K : Set E) (hc : IsCompact K)
    (hcv : Convex ℝ K) (hd : 2≤Module.finrank ℝ E)
    (hV : (volume : Measure E) (closedBall (0:E) 1)=(volume : Measure E) K)
    (e:E) (he : ‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner : closedBall (0:E) (1-h) ⊆ K)
    (houter : K⊆closedBall (0:E) (1+h))
    (hapex : (1+h) • e∈K) :
    outwardSharpMomentCoefficient e - h*outwardMomentErrorCoefficient e ≤
      ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
        (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1))) /
      h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let L : Submodule ℝ E := ℝ ∙ e
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ Lᗮ
  let G := (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
    (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1))
  let A := (volume : Measure E).real (closedBall (0:E) 1)
  let W := (volume : Measure Lᗮ).real (closedBall 0 1)
  have hA : 0<A := ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hbase : 0≤2*(d+2)/d := by positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt hbase
  have hTle : T^2≤4 := by
    rw [hT2]
    apply (div_le_iff₀ hd0).2
    linarith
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
    have hh := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
  have hcal : T^2/2=ConeCalibration.b (m:ℝ) := by
    rw [hT2]
    unfold ConeCalibration.b
    have hm3 : (m:ℝ)+3=d+2 := by linarith
    rw [hmc,hm3]
    ring
  obtain ⟨Kp,hcP,hcvP,hiP,hoP,hapP,hMom⟩ :=
    ambient_moment_defect_ge_top_profile K hc hcv hd hV e he hh hh1 hsafe herr hinner houter hapex
  have hAng := horizontal_calibrated_lower Kp hcP hcvP hm hh hh1 hT hsafe hcal hiP hoP hapP
  have hRaw := hAng.trans hMom
  change h^(((m:ℝ)+4)/2) *
      (W*(8*T^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4)))-
        (6*h*(1+2*T^2)^3)*T^m*W) ≤ A*G at hRaw
  have hm2 : (m:ℝ)+2=d+1 := by linarith
  have hm4 : (m:ℝ)+4=d+3 := by linarith
  rw [hmc,hm2,hm4] at hRaw
  let P := h^((d+3)/2)
  have hP : 0<P := Real.rpow_pos_of_pos hh _
  change outwardSharpMomentCoefficient e - h*outwardMomentErrorCoefficient e ≤ G/P
  apply (le_div_iff₀ hP).2
  apply le_of_mul_le_mul_left _ hA
  have heq : A*((outwardSharpMomentCoefficient e - h*outwardMomentErrorCoefficient e)*P) =
      P*(W*(8*T^m/(d^2*(d+1)*(d+3)))-(6*h*(1+2*T^2)^3)*T^m*W) := by
    unfold outwardSharpMomentCoefficient outwardMomentErrorCoefficient outwardVolumeRatio
    change A*((W/A*(8*T^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))-
      h*(6*(1+2*T^2)^3*T^(Module.finrank ℝ E-1)*(W/A)))*P)=_
    rw [←hmn]
    field_simp
  rw [heq]
  exact hRaw

end OutwardTopGraph
#print axioms OutwardTopGraph.actual_outward_sharp_moment_lower
