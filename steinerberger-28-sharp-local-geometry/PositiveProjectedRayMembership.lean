/- SPDX-License-Identifier: MIT -/
import NegativeProjectedParametrization
import OutwardTopSliceGeometry
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At the corresponding transverse location, true positive radial
membership is equivalent to the top point's actual radial norm being
at least the test radius. The zero-height fibre lies in the inner ball. -/
theorem positive_radial_membership_iff_top_radius
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h s:ℝ} (hh:0<h) (hh1:h<1) (hs:0<s)
    (hi:closedBall (0:E) (1-h)⊆K)
    (f:E) (hf:‖f‖=1) (hdot:0≤⟪f,e⟫_ℝ)
    (hTrans:‖s•(canonicalAxisCoordinates e he f).2‖≤1-h) :
    s•f∈K ↔ s≤‖axisTopPoint K e he h (s•(Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2)‖ := by
  let F := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  let y := s•(Real.sqrt h)⁻¹•(F f).2
  let p := axisTopPoint K e he h y
  have hY : Real.sqrt h•y=s•(F f).2 := by
    unfold y
    rw [smul_smul,smul_smul]
    congr 1
    field_simp [Real.sqrt_ne_zero'.mpr hh]
  have hcP : IsCompact Kp := hc.image F.toLinearMap.continuous_of_finiteDimensional
  have hcvP : Convex ℝ Kp := hcv.linear_image F.toLinearMap
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hZero : ((0:ℝ),s•(F f).2)∈Kp := by
    let q:= F.symm ((0:ℝ),s•(F f).2)
    have hFq : F q=(0,s•(F f).2) := F.apply_symm_apply _
    have hqn := hN q
    rw [hFq] at hqn
    have hq : ‖q‖≤1-h := by
      apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0≤1-h)).1
      have H := pow_le_pow_left₀ (norm_nonneg _) hTrans 2
      linarith
    refine ⟨q,hi ?_,hFq⟩
    rwa [mem_closedBall,dist_zero_right]
  have hTop0 : 0≤top Kp (s•(F f).2) := le_top_of_mem Kp hcP hZero
  have hq0 : 0≤s*(F f).1 := by
    rw [canonicalAxisCoordinates_fst e he f]
    exact mul_nonneg hs.le hdot
  have hFp : F p=(top Kp (Real.sqrt h•y),Real.sqrt h•y) := by unfold p axisTopPoint; exact F.apply_symm_apply _
  have hpN := hN p
  rw [hFp,hY] at hpN
  change (top Kp (s•(F f).2))^2+‖s•(F f).2‖^2=‖p‖^2 at hpN
  have hfN := hN f
  rw [hf] at hfN
  have hsN : ‖s•(F f).2‖^2=s^2*‖(F f).2‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_pow]
  rw [hsN] at hpN
  have hfsq := congrArg (fun z:ℝ=>s^2*z) hfN
  have hFsf : F (s•f)=(s*(F f).1,s•(F f).2) := by rw [map_smul]; rfl
  change s•f∈K ↔ s≤‖p‖
  constructor
  · intro hm
    have hmP : (s*(F f).1,s•(F f).2)∈Kp := ⟨s•f,hm,hFsf⟩
    have ht := le_top_of_mem Kp hcP hmP
    have ht2 := (sq_le_sq₀ hq0 hTop0).2 ht
    apply (sq_le_sq₀ hs.le (norm_nonneg _)).1
    nlinarith only [ht2,hpN,hfsq]
  · intro hR
    have hr2 := (sq_le_sq₀ hs.le (norm_nonneg _)).2 hR
    have htop : s*(F f).1≤top Kp (s•(F f).2) := by
      apply (sq_le_sq₀ hq0 hTop0).1
      nlinarith only [hr2,hpN,hfsq]
    have hm := vertical_between_zero_top_mem Kp hcP hcvP hZero hq0 htop
    rw [←hFsf] at hm
    obtain ⟨q,hq,hFq⟩ := hm
    exact F.injective hFq ▸ hq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Convexity and actual presence of zero convert presence along any
larger radius to presence at a prescribed positive radius. -/
theorem radial_mem_of_larger_radius (K:Set E) (hcv:Convex ℝ K) (h0:(0:E)∈K)
    {s r:ℝ} (hs:0<s) (hsr:s≤r) (f:E) (hm:r•f∈K) : s•f∈K := by
  let q := s/r
  have hr : 0<r := hs.trans_le hsr
  have hq0 : 0≤q := div_nonneg hs.le hr.le
  have hq1 : q≤1 := (div_le_one hr).2 hsr
  have H := hcv hm h0 hq0 (sub_nonneg.mpr hq1) (by ring : q+(1-q)=1)
  rw [smul_zero,add_zero,smul_smul] at H
  have hqr : q*r=s := div_mul_cancel₀ _ hr.ne'
  rwa [hqr] at H

end SharpMomentGeometry
#print axioms SharpMomentGeometry.positive_radial_membership_iff_top_radius
#print axioms SharpMomentGeometry.radial_mem_of_larger_radius
