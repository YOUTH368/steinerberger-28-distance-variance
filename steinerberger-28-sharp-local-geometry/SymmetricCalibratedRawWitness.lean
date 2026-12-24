/- SPDX-License-Identifier: MIT -/
import SymmetricAmbientReverse
import OutwardWitnessCalibrationDimension
import OutwardWitnessSignedMoment
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual ambient raw cone witness, with its sharp radial coefficient,
exact Hausdorff height and sufficiently small mismatch mass. -/
theorem calibrated_ambient_symmetric_raw_witness (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let A := (d+3)/2
    ∃ (K:ℝ→Set E) (C:ℝ), 0≤C ∧
      (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (K h) ∧ Convex ℝ (K h) ∧
        Bornology.IsBounded (K h) ∧ (∀ x∈K h,-x∈K h) ∧ (volume : Measure E) (K h)≠0 ∧
        (∀ x∈K h, ‖x‖≤2) ∧ hausdorffDist (K h) B=h ∧
        (volume : Measure E).real ((K h\B)∪(B\K h))/V≤C*h^(A-1)) ∧
      Tendsto (fun h:ℝ=>V⁻¹*((∫ x:E in K h,‖x‖^2-1)-
        (∫ x:E in B,‖x‖^2-1))/h^A) (𝓝[>] 0) (𝓝 (2*outwardSharpMomentCoefficient e)) := by
  dsimp only
  let P := (ℝ∙e)ᗮ
  let m := Module.finrank ℝ P
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let A := (d+3)/2
  let c := calibratedConeSlope m
  obtain ⟨hDim,_,hCoeff⟩ := calibrated_cone_ambient_coefficient e he hd
  change m+1=Module.finrank ℝ E at hDim
  have hmc : (m:ℝ)+1=d := by
    change (m:ℝ)+1=(Module.finrank ℝ E:ℝ)
    exact_mod_cast hDim
  have hm : 0<m := by omega
  obtain ⟨hc,hc2,hc4⟩ := calibrated_cone_slope_range m hm
  obtain ⟨K,hK⟩ := ambient_reverse_symmetric_witness e he hc hc2 hc4
  let T := c+Real.sqrt (c^2-2)+1
  have hT : c+Real.sqrt (c^2-2)<T := by unfold T; linarith
  have htpos : 0<T := by unfold T; positivity
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  let C := 2*((1+c*T+T^2)*T^m*(volume : Measure P).real (closedBall (0:P) 1))/V
  have hC : 0≤C := by unfold C; positivity
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hs : ∀ᶠ h:ℝ in 𝓝[>] 0,h<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hmass := eventually_cone_mismatch_volume (E:=P) hc hc2 hT
  have hdouble := eventually_symmetricWitnessDiff_moments (E:=P) hc hc2 hc4
  refine ⟨K,C,hC,?_,?_⟩
  · filter_upwards [hK,hp,hs,hmass,hdouble] with h hk hh hh1 hmass' hdb
    dsimp only at hk hmass' hdb ⊢
    rcases hk with ⟨hcK,hcv,hsym,hinner,houter,hHaus,hEq,_⟩
    have hvol : (volume : Measure E) (K h)≠0 := by
      exact ne_of_gt ((measure_closedBall_pos volume (0:E) (by linarith : 0<1-h)).trans_le (measure_mono hinner))
    have hR : ∀ x∈K h, ‖x‖≤2 := by
      intro x hx
      have hn : ‖x‖≤1+h := by simpa only [mem_closedBall,dist_zero_right] using houter hx
      linarith
    refine ⟨hcK.isClosed,hcv,hcK.isBounded,hsym,hvol,hR,hHaus,?_⟩
    have hEq' := congrArg ENNReal.toReal hEq
    change (volume : Measure E).real ((K h\B)∪(B\K h)) =
      ((volume : Measure ℝ).prod (volume : Measure P)).real
        ((symmetricConeWitness (E:=P) c h\ballSquared 1)∪(ballSquared 1\symmetricConeWitness (E:=P) c h)) at hEq'
    change (volume : Measure E).real ((K h\B)∪(B\K h))/V≤C*h^(A-1)
    rw [hEq']
    change  ((volume : Measure ℝ).prod (volume : Measure P)).real (symmetricWitnessDiff c h)/V ≤ _
    rw [hdb.1]
    change 2*((volume : Measure ℝ).prod (volume : Measure P)).real (witnessDiff c h)/V ≤ _
    calc
      _ ≤ (2*(((1+c*T+T^2)*T^m*(volume : Measure P).real (closedBall (0:P) 1))*h^((m:ℝ)/2+1)))/V :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass' (by norm_num)) hV.le
      _ = _ := by
        have hA : (m:ℝ)/2+1=A-1 := by unfold A; linarith
        rw [hA]; unfold C; ring
  · have hLim := calibrated_witness_raw_moment_limit (E:=P) hm
    have hExp : ((m:ℝ)+4)/2=A := by unfold A; linarith
    change Tendsto (fun h:ℝ=>witnessRawMoment (E:=P) c h/h^(((m:ℝ)+4)/2))
      (𝓝[>] 0) (𝓝 (calibratedConeMomentCoefficient P)) at hLim
    rw [hExp] at hLim
    have hLim' := hLim.const_mul (2*V⁻¹)
    have hCoeff' : (2*V⁻¹)*calibratedConeMomentCoefficient P=2*outwardSharpMomentCoefficient e := by
      change calibratedConeMomentCoefficient P / V=outwardSharpMomentCoefficient e at hCoeff
      rw [←hCoeff]; ring
    rw [hCoeff'] at hLim'
    apply hLim'.congr'
    filter_upwards [hK,hdouble] with h hk hdb
    dsimp only at hk hdb
    rw [raw_signed_radial_moment_eq_symmdiff (K h) hk.1.isClosed.measurableSet hk.1.isBounded,
      hk.2.2.2.2.2.2.2]
    change _ = V⁻¹*(∫ p:ℝ×P in symmetricWitnessDiff c h, |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure P)))/h^A
    rw [hdb.2]
    unfold witnessRawMoment
    ring
end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_ambient_symmetric_raw_witness
