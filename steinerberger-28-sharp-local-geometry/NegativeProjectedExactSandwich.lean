/- SPDX-License-Identifier: MIT -/
import NegativeProjectedParametrization
import SharpActualNegativeLevelShape
import RadialAnnulusClamp
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact set sandwich (not merely Hausdorff approximation) for the
genuine projected inward radial directions. The annulus endpoints are
rescaled by the actual test-ray radius s=1−τh. -/
theorem projected_negative_exact_rescaled_sandwich
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {h τ η:ℝ} (hh:0<h) (hhSmall:h<1/400)
    (hτ:0<τ) (hτ1:τ≤1) (hη:0<η) (hτlo:0<τ-η)
    (hτhi:τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (hSmallErr:h≤η)
    (hi:closedBall (0:E) (1-h)⊆K)
    (hBound:∀ y∈projectedNegativeRadialSet K e he h τ, ‖y‖≤10)
    (hTop:∀ x:(ℝ∙e)ᗮ,‖x‖≤10→0≤top (axisProductBody K e he) (Real.sqrt h•x))
    (hProfile:∀ x:(ℝ∙e)ᗮ,‖x‖≤10→
      |(‖axisTopPoint K e he h x‖^2-1)/(2*h)-calibratedRadialExcessProfile e x|<η/2) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let s := 1-τ*h
    radialAnnulus (calibratedNegativeInnerRadius T (τ+η)/s)
      (calibratedNegativeOuterRadius T (τ+η)/s) ⊆ projectedNegativeRadialSet K e he h τ ∧
    projectedNegativeRadialSet K e he h τ ⊆ radialAnnulus
      (calibratedNegativeInnerRadius T (τ-η)/s) (calibratedNegativeOuterRadius T (τ-η)/s) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let s := 1-τ*h
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  let F := canonicalAxisCoordinates e he
  have hd' : (2:ℝ)≤d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hTle : T≤2 := by
    have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd0
    have hT0 : 0<T := by unfold T calibratedRadius; positivity
    have H' : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hs0 : 0<s := by unfold s; nlinarith [mul_le_mul_of_nonneg_right hτ1 hh.le]
  have hs1 : s≤1 := by unfold s; nlinarith [mul_nonneg hτ.le hh.le]
  have hsHalf : 1/2≤s := by unfold s; nlinarith [mul_le_mul_of_nonneg_right hτ1 hh.le]
  have hhi := calibratedNegativeDimension_radius_spec hd0 (by positivity : 0<τ+η) hτhi
  have hlo := calibratedNegativeDimension_radius_spec hd0 hτlo (show τ-η<1/(d*(d+2)) by linarith)
  change 0<a (τ+η) ∧ a (τ+η)<b (τ+η) ∧ b (τ+η)<T ∧ _ at hhi
  change 0<a (τ-η) ∧ a (τ-η)<b (τ-η) ∧ b (τ-η)<T ∧ _ at hlo
  constructor
  · intro y hy
    change a (τ+η)/s≤‖y‖ ∧ ‖y‖≤b (τ+η)/s at hy
    let x := s•y
    have hxNorm : ‖x‖=s*‖y‖ := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0]
    have hxAnn : a (τ+η)≤‖x‖ ∧ ‖x‖≤b (τ+η) := by
      rw [hxNorm]
      constructor
      · have H := (div_le_iff₀ hs0).1 hy.1
        linarith only [H]
      · have H := (le_div_iff₀ hs0).1 hy.2
        linarith only [H]
    have hx10 : ‖x‖≤10 := hxAnn.2.trans (hhi.2.2.1.le.trans (hTle.trans (by norm_num)))
    have hy4 : ‖y‖≤4 := by
      apply (le_of_mul_le_mul_right ?_ hs0)
      have H := (le_div_iff₀ hs0).1 hy.2
      have hb : b (τ+η)≤2 := hhi.2.2.1.le.trans hTle
      nlinarith only [H,hb,hsHalf]
    have hyh : h*‖y‖^2≤1 := by
      have H : ‖y‖^2≤16 := by
        have H' := (sq_le_sq₀ (norm_nonneg y) (show (0:ℝ)≤4 by norm_num)).2 hy4
        nlinarith only [H']
      have H' := mul_le_mul_of_nonneg_left H hh.le
      linarith
    obtain ⟨f,hf,hdot,hyEq⟩ := projected_unit_ray_parametrization e he hh y hyh
    have hLevel := (calibrated_radial_profile_negative_level_iff e he hd
      (show 0<τ+η by positivity) hτhi x).2 hxAnn
    have hE := abs_lt.mp (hProfile x hx10)
    have hQ : (‖axisTopPoint K e he h x‖^2-1)/(2*h)< -τ := by linarith only [hLevel,hE.2,hη]
    have hp2 := (div_lt_iff₀ (show 0<2*h by positivity)).1 hQ
    have hp : ‖axisTopPoint K e he h x‖<s := by
      apply (sq_lt_sq₀ (norm_nonneg _) hs0.le).1
      unfold s
      nlinarith only [hp2,sq_nonneg (τ*h)]
    have hY : Real.sqrt h•x=s•(F f).2 := by
      unfold x
      change y=(Real.sqrt h)⁻¹•(F f).2 at hyEq
      rw [hyEq,smul_smul,smul_smul]
      congr 1
      field_simp [Real.sqrt_ne_zero'.mpr hh]
    have ht := hTop x hx10
    rw [hY] at ht
    have hm : s•f∉K := by
      apply strict_top_radius_forces_missing_ray K hc e he hh hs0 f hf hdot ht
      change ‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(F f).2)‖<s
      rw [←hyEq]
      exact hp
    exact ⟨f,hf,hdot,hm,hyEq⟩
  · intro y hy
    have hy10 := hBound y hy
    obtain ⟨f,hf,hdot,hm,hyEq⟩ := hy
    let x := s•y
    have hxNorm : ‖x‖=s*‖y‖ := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0]
    have hX : Real.sqrt h*10≤1-h := by
      have hhS : Real.sqrt h<1/20 := by
        apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
        rw [Real.sq_sqrt hh.le]
        norm_num
        linarith
      linarith
    have hB : ‖(Real.sqrt h)⁻¹•(F f).2‖≤10 := by rwa [←hyEq]
    obtain ⟨hx,hXY,hQ⟩ := missing_radial_direction_axis_top K hc hcv e he hh (by linarith) hτ hτ1 hi f hf hdot hm hX hB
    change ‖s•(Real.sqrt h)⁻¹•(F f).2‖≤10 at hx
    change (‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(F f).2)‖^2-1)/(2*h)< -τ+τ^2*h/2 at hQ
    rw [←hyEq] at hx hQ
    have hE := abs_lt.mp (hProfile x hx)
    have hτsq : τ^2≤1 := by nlinarith
    have hErr : τ^2*h/2≤η/2 := by
      have H := mul_le_mul_of_nonneg_right hτsq hh.le
      linarith
    have hLev : calibratedRadialExcessProfile e x≤-(τ-η) := by
      change (‖axisTopPoint K e he h x‖^2-1)/(2*h)< -τ+τ^2*h/2 at hQ
      linarith only [hQ,hErr,hE.1]
    have hAnn := (calibrated_radial_profile_negative_level_iff e he hd hτlo (show τ-η<1/(d*(d+2)) by linarith) x).1 hLev
    change a (τ-η)≤‖x‖ ∧ ‖x‖≤b (τ-η) at hAnn
    rw [hxNorm] at hAnn
    change a (τ-η)/s≤‖y‖ ∧ ‖y‖≤b (τ-η)/s
    exact ⟨(div_le_iff₀ hs0).2 (by linarith only [hAnn.1]),(le_div_iff₀ hs0).2 (by linarith only [hAnn.2])⟩

#print axioms projected_negative_exact_rescaled_sandwich
end SharpMomentGeometry
