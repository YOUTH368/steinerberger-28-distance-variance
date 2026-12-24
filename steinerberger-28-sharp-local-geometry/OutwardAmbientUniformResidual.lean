/- SPDX-License-Identifier: MIT -/
import OutwardProfileLipschitz
import SharpLipschitzL2Lower
import SharpVarianceResidualUniform
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Signed actual normalized top-height deviation in the actual apex
direction, on the transverse normalized calibrated disk. -/
def axisTopDeviation (K:Set E) (e:E) (he:‖e‖=1) (h:ℝ) (x:(ℝ∙e)ᗮ) : ℝ :=
  normalizedTopDeviation (axisProductBody K e he) h (calibratedRadius (Module.finrank ℝ E:ℝ)) x

/-- The explicit dimension-dependent Lipschitz bound holds for all
actual outward apex profiles at sufficiently small true height. -/
theorem axisTopDeviation_lipschitz
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    LipschitzOnWith (Real.toNNReal (profileLipschitzBound (Module.finrank ℝ E-1) T))
      (axisTopDeviation K e he h) (closedBall (0:(ℝ∙e)ᗮ) T) := by
  dsimp only
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ Lᗮ
  let Kp := axisProductBody K e he
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hbase : 0≤2*(d+2)/d := by positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt hbase
  have hTle : T^2≤4 := by
    rw [hT2]
    apply (div_le_iff₀ hd0).2
    linarith
  have hT' : T≤2 := by nlinarith
  have hh1 : h≤1/2 := by linarith
  have hsafe : h*(T+2)^2<(1-h)^2 := by
    have hbound : (T+2)^2≤16 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hbound hh.le
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤63/64)
      (show (63:ℝ)/64≤1-h by linarith) 2
    linarith
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have h := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,hoP,hapP,_⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hLip := normalizedTopDeviation_lipschitz Kp hcP hcvP hm hh hh1 hT hsafe hiP hoP hapP
  change LipschitzOnWith (Real.toNNReal (profileLipschitzBound (Module.finrank ℝ E-1) T))
    (normalizedTopDeviation Kp h T) (closedBall (0:Lᗮ) T)
  rw [←hmn]
  exact hLip

/-- Quantitative pointwise rigidity: a large actual top-height deviation
anywhere in the entire normalized calibrated disk forces explicit
normalized Haar L² residual. The lower bound includes boundary points
and is uniform over all actual apex directions. -/
theorem axisTopResidual_lower_of_large
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hd:2≤Module.finrank ℝ E)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) {ε ρ:ℝ} (hε:0<ε) (hρ:0<ρ)
    (hρT:ρ≤calibratedRadius (Module.finrank ℝ E:ℝ))
    (hsmall:2*ρ*profileLipschitzBound (Module.finrank ℝ E-1)
      (calibratedRadius (Module.finrank ℝ E:ℝ))≤ε/2)
    (x:(ℝ∙e)ᗮ) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hlarge:ε≤|axisTopDeviation K e he h x|) :
    (ε/2)^2*ρ^(Module.finrank ℝ E-1)*outwardVolumeRatio e≤axisTopResidual K e he h := by
  let L : Submodule ℝ E := ℝ∙e
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let m := Module.finrank ℝ Lᗮ
  let Kp := axisProductBody K e he
  let A := (volume:Measure E).real (closedBall (0:E) 1)
  let W := (volume:Measure Lᗮ).real (closedBall 0 1)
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
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ L=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have h := L.finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmn : m=Module.finrank ℝ E-1 := by omega
  have hm : 0<m := by omega
  obtain ⟨hF,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  obtain ⟨hcP,hcvP,hiP,_,_,_⟩ := ambient_apex_transport_of_coordinates K hc hcv e
    (canonicalAxisCoordinates e he) hF hFe hN hh hh1 hinner houter hapex
  have hInt : IntegrableOn (fun x:Lᗮ=>axisTopDeviation K e he h x^2) (closedBall 0 T) volume := by
    change IntegrableOn (normalizedTopResidual Kp h T) (closedBall 0 T) volume
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (normalizedTopResidual_continuousOn Kp hcP hcvP hh hh1 hsafe hiP)
  have hLip := axisTopDeviation_lipschitz K hc hcv hd e he hh hhsmall hinner houter hapex
  have hL0 : 0≤profileLipschitzBound (Module.finrank ℝ E-1) T := by rw [←hmn]; exact (profileLipschitzBound_pos m hm hT).le
  have hLow := SharpMomentGeometry.lipschitz_ball_L2_lower_of_large
    (axisTopDeviation K e he h) hT hL0 hρ hρT hε hsmall hLip hInt x hx hlarge
  change (ε/2)^2*ρ^m*W≤∫ x:Lᗮ in closedBall 0 T,normalizedTopResidual Kp h T x at hLow
  change (ε/2)^2*ρ^(Module.finrank ℝ E-1)*(W/A)≤
    (∫ x:Lᗮ in closedBall 0 T,normalizedTopResidual Kp h T x)/A
  rw [←hmn]
  calc
    _ = ((ε/2)^2*ρ^m*W)/A := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hLow hA.le

end OutwardTopGraph
#print axioms OutwardTopGraph.axisTopDeviation_lipschitz
#print axioms OutwardTopGraph.axisTopResidual_lower_of_large
