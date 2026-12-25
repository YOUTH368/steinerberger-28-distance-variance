/- SPDX-License-Identifier: MIT -/
import PositiveProjectedRayMembership
import SymmetricProjectedDisk
import SharpActualRadialLevelShape
import CalibratedNegativeDimension
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact rescaled disk inclusions for actual outward radial superlevels.
The same genuine ray radius s=1+τh scales both disks, with strictly
positive level margin. -/
theorem projected_positive_exact_rescaled_disk_sandwich
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E)
    {h τ η:ℝ} (hh:0<h) (hhSmall:h<1/1600)
    (hτ:0<τ) (hη:0<η) (hτlo:0<τ-η) (hτhi:τ+η<1)
    (hSmallErr:h≤η)
    (hi:closedBall (0:E) (1-h)⊆K)
    (hBound:∀ y∈projectedPositiveRadialSet K e he h τ, ‖y‖≤8)
    (hProfile:∀ x:(ℝ∙e)ᗮ,‖x‖≤10→
      |(‖axisTopPoint K e he h x‖^2-1)/(2*h)-calibratedRadialExcessProfile e x|<η/2) :
    let T:=calibratedRadius (Module.finrank ℝ E:ℝ)
    let s:=1+τ*h
    closedBall (0:(ℝ∙e)ᗮ) (calibratedRadialLevelRadius T (τ+η)/s) ⊆
      projectedPositiveRadialSet K e he h τ ∧
    projectedPositiveRadialSet K e he h τ ⊆
      closedBall 0 (calibratedRadialLevelRadius T (τ-η)/s) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let s := 1+τ*h
  let a := calibratedRadialLevelRadius T
  let F := canonicalAxisCoordinates e he
  have hd' : (2:ℝ)≤d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hTle : T≤2 := by
    have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd0
    have H' : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hτ1 : τ≤1 := by linarith
  have hs0 : 0<s := by unfold s; positivity
  have hs1 : 1≤s := by unfold s; nlinarith [mul_nonneg hτ.le hh.le]
  have hsUpper : s≤1+h := by unfold s; nlinarith [mul_le_mul_of_nonneg_right hτ1 hh.le]
  have hSqrt : Real.sqrt h<1/40 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt hh.le]
    norm_num
    linarith
  have hSmallTrans : Real.sqrt h*10≤1-h := by linarith
  have hhi := calibrated_radial_level_radius_spec hT (by positivity : 0<τ+η) hτhi
  have hlo := calibrated_radial_level_radius_spec hT hτlo (show τ-η<1 by linarith)
  have haHi : a (τ+η)<T := hhi.2.1
  have hτsq : τ^2≤1 := by nlinarith
  constructor
  · intro y hy
    rw [mem_closedBall,dist_zero_right] at hy
    change ‖y‖≤a (τ+η)/s at hy
    let x := s•y
    have hxNorm : ‖x‖=s*‖y‖ := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0]
    have hxDisk : ‖x‖≤a (τ+η) := by
      rw [hxNorm]
      have H := (le_div_iff₀ hs0).1 hy
      linarith only [H]
    have hx10 : ‖x‖≤10 := hxDisk.trans (haHi.le.trans (hTle.trans (by norm_num)))
    have hy2 : ‖y‖≤2 := by
      have H := (le_div_iff₀ hs0).1 hy
      have ha2 : a (τ+η)≤2 := haHi.le.trans hTle
      have H' := mul_le_mul_of_nonneg_right hs1 (norm_nonneg y)
      nlinarith only [H,ha2,H']
    have hyh : h*‖y‖^2≤1 := by
      have H' := (sq_le_sq₀ (norm_nonneg y) (show (0:ℝ)≤2 by norm_num)).2 hy2
      have H : ‖y‖^2≤4 := by nlinarith only [H']
      have H'' := mul_le_mul_of_nonneg_left H hh.le
      linarith
    obtain ⟨f,hf,hdot,hyEq⟩ := projected_unit_ray_parametrization e he hh y hyh
    have hLevel := (calibrated_radial_profile_level_iff e he hd (by positivity : 0<τ+η) hτhi x).2 hxDisk
    have hE := abs_lt.mp (hProfile x hx10)
    have hQ : τ+η/2<(‖axisTopPoint K e he h x‖^2-1)/(2*h) := by linarith only [hLevel,hE.1]
    have hp2 := (lt_div_iff₀ (show 0<2*h by positivity)).1 hQ
    have hp : s≤‖axisTopPoint K e he h x‖ := by
      apply (sq_le_sq₀ hs0.le (norm_nonneg _)).1
      have hErr : τ^2*h≤η := by
        have H := mul_le_mul_of_nonneg_right hτsq hh.le
        linarith
      unfold s
      nlinarith only [hp2,mul_le_mul_of_nonneg_right hErr hh.le]
    have hY : Real.sqrt h•x=s•(F f).2 := by
      unfold x
      change y=(Real.sqrt h)⁻¹•(F f).2 at hyEq
      rw [hyEq,smul_smul,smul_smul]
      congr 1
      field_simp [Real.sqrt_ne_zero'.mpr hh]
    have hTrans : ‖s•(F f).2‖≤1-h := by
      rw [←hY,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hh)]
      exact (mul_le_mul_of_nonneg_left hx10 (Real.sqrt_nonneg _)).trans hSmallTrans
    have hm : s•f∈K := by
      apply (positive_radial_membership_iff_top_radius K hc hcv e he hh (by linarith) hs0 hi f hf hdot hTrans).2
      change s≤‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(F f).2)‖
      rw [←hyEq]
      exact hp
    exact ⟨f,hf,hdot,⟨s,le_rfl,hm⟩,hyEq⟩
  · intro y hy
    have hy8:=hBound y hy
    obtain ⟨f,hf,hdot,⟨r,hr,hm⟩,hyEq⟩ := hy
    let x := s•y
    have hxNorm : ‖x‖=s*‖y‖ := by unfold x; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0]
    have hx10 : ‖x‖≤10 := by
      rw [hxNorm]
      have H := mul_le_mul_of_nonneg_left hy8 hs0.le
      linarith only [H,hsUpper,hhSmall]
    have hY : Real.sqrt h•x=s•(F f).2 := by
      unfold x
      change y=(Real.sqrt h)⁻¹•(F f).2 at hyEq
      rw [hyEq,smul_smul,smul_smul]
      congr 1
      field_simp [Real.sqrt_ne_zero'.mpr hh]
    have hTrans : ‖s•(F f).2‖≤1-h := by
      rw [←hY,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hh)]
      exact (mul_le_mul_of_nonneg_left hx10 (Real.sqrt_nonneg _)).trans hSmallTrans
    have h0 : (0:E)∈K := hi (by rw [mem_closedBall,dist_self]; linarith)
    have hsMem : s•f∈K := radial_mem_of_larger_radius K hcv h0 hs0 hr f hm
    have hp := (positive_radial_membership_iff_top_radius K hc hcv e he hh (by linarith) hs0 hi f hf hdot hTrans).1 hsMem
    change s≤‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(F f).2)‖ at hp
    rw [←hyEq] at hp
    have hp2 := (sq_le_sq₀ hs0.le (norm_nonneg _)).2 hp
    have hQ : τ≤(‖axisTopPoint K e he h x‖^2-1)/(2*h) := by
      apply (le_div_iff₀ (show 0<2*h by positivity)).2
      change s^2≤‖axisTopPoint K e he h x‖^2 at hp2
      unfold s at hp2
      nlinarith only [hp2,sq_nonneg (τ*h)]
    have hE := abs_lt.mp (hProfile x hx10)
    have hLev : τ-η≤calibratedRadialExcessProfile e x := by linarith only [hQ,hE.2,hη]
    have hDisk := (calibrated_radial_profile_level_iff e he hd hτlo (show τ-η<1 by linarith) x).1 hLev
    change ‖x‖≤a (τ-η) at hDisk
    rw [hxNorm] at hDisk
    rw [mem_closedBall,dist_zero_right]
    exact (le_div_iff₀ hs0).2 (by linarith only [hDisk])

#print axioms projected_positive_exact_rescaled_disk_sandwich
end SharpMomentGeometry
