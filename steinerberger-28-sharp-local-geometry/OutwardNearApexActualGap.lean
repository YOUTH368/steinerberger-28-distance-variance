/- SPDX-License-Identifier: MIT -/
import OutwardNearApexCoordinates
import OutwardNearApexScalarGap
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A second genuine apex whose direction differs from the first by
between ε√h and 8√h forces a positive deviation from the full calibrated
blow-up profile somewhere in a fixed normalized disk of radius 16. -/
theorem near_second_apex_actual_profile_gap
    (K:Set E) (hc:IsCompact K) (hd:2≤Module.finrank ℝ E)
    (e f:E) (he:‖e‖=1) (hf:‖f‖=1) {h ε r debt:ℝ}
    (hh:0<h) (hhsmall:h≤1/64) (hε:0<ε)
    (hδhi:‖e-f‖≤8*Real.sqrt h) (hδlo:ε*Real.sqrt h≤‖e-f‖)
    (hdebt:0≤debt) (hdebthi:debt≤1/2) (hrEq:r=1+h*(1-debt))
    (hapex:r•f∈K) :
    ∃ y:(ℝ∙e)ᗮ, ‖y‖≤16 ∧
      min (ε/4) 1-debt-2048*h≤
        normalizedTopHeight (axisProductBody K e he) h y-calibratedFullTopProfile e y := by
  let F := canonicalAxisCoordinates e he
  let p := F (r•f)
  let y := (Real.sqrt h)⁻¹•p.2
  let z := (p.1-1)/h
  let δ := ‖e-f‖
  let d : ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let Kp := axisProductBody K e he
  have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
  have hTle : T≤2 := by
    have H : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hrlo : 1≤r := by rw [hrEq]; linarith [mul_nonneg hh.le (show 0≤1-debt by linarith)]
  have hrhi : r≤1+h := by rw [hrEq]; linarith [mul_nonneg hh.le hdebt]
  obtain ⟨hz,hy,hE,hRepr⟩ := near_second_apex_scaled_coordinates e f he hf hh (by linarith) hrEq
  have hGap := near_second_apex_scalar_gap hh hhsmall hε (norm_nonneg (e-f)) hδhi hδlo
    (norm_nonneg y) hT hTle hrlo hrhi hdebt hdebthi hz hy hE
  obtain ⟨hy16,hGap⟩ := hGap
  have hcP : IsCompact Kp := hc.image F.toLinearMap.continuous_of_finiteDimensional
  have hp : p∈Kp := ⟨r•f,hapex,rfl⟩
  have hTop : p.1≤top Kp p.2 := le_top_of_mem Kp hcP hp
  have hZtop : z≤normalizedTopHeight Kp h y := by
    unfold z normalizedTopHeight
    rw [hRepr]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hTop _) hh.le
  have hprof := (calibrated_full_profile_join e he hd).2.2 y
  refine ⟨y,hy16,?_⟩
  have hEq : calibratedFullTopProfile e y=
      if ‖y‖≤T then 1-((1+T^2/2)/T)*‖y‖ else -‖y‖^2/2 := by
    unfold calibratedFullTopProfile
    change (if ‖y‖≤T then _ else _)=_
    rw [hprof]
  rw [hEq]
  exact hGap.trans (sub_le_sub_right hZtop _)

end OutwardTopGraph
#print axioms OutwardTopGraph.near_second_apex_actual_profile_gap
