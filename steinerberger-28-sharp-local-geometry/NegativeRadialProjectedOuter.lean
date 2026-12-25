/- SPDX-License-Identifier: MIT -/
import SharpActualRadialTopGraph
import OutwardAxisGeometry
import OutwardTopSliceGeometry
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A missing genuine inward radial point on the oriented hemisphere
bounds the signed top-graph excess from above at its actual transverse
projection. Explicitly, the discrepancy of coordinates is O(h). -/
theorem missing_radial_direction_axis_top
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h τ R:ℝ} (hh:0<h) (hh2:h<1/2)
    (hτ:0<τ) (hτ1:τ≤1)
    (hinner:closedBall (0:E) (1-h)⊆K)
    (f:E) (hf:‖f‖=1) (hDot:0≤⟪f,e⟫_ℝ)
    (hMissing:(1-τ*h)•f∉K)
    (hSmall:Real.sqrt h*R≤1-h)
    (hBound:‖(Real.sqrt h)⁻¹ • (canonicalAxisCoordinates e he f).2‖≤R) :
    let y := (Real.sqrt h)⁻¹ • (canonicalAxisCoordinates e he f).2
    let x := (1-τ*h)•y
    ‖x‖≤R ∧ ‖x-y‖≤R*h ∧
    (‖axisTopPoint K e he h x‖^2-1)/(2*h) < -τ+τ^2*h/2 := by
  dsimp only
  let s := 1-τ*h
  let F := canonicalAxisCoordinates e he
  let Kp := axisProductBody K e he
  let y := (Real.sqrt h)⁻¹ • (F f).2
  let x := s•y
  have hs0 : 0<s := by
    unfold s
    nlinarith [mul_le_mul_of_nonneg_right hτ1 hh.le]
  have hs1 : s≤1 := by unfold s; nlinarith only [mul_nonneg hτ.le hh.le]
  have hR : 0≤R := (norm_nonneg _).trans hBound
  have hx : ‖x‖≤R := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left hBound hs0.le).trans (by simpa using mul_le_mul_of_nonneg_right hs1 hR)
  have hxy : ‖x-y‖≤R*h := by
    unfold x
    rw [←show (s-1)•y=s•y-y by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs1)]
    have heq : -(s-1)=τ*h := by unfold s; ring
    rw [heq]
    calc
      _≤(τ*h)*R := mul_le_mul_of_nonneg_left hBound (by positivity)
      _≤1*h*R := by gcongr
      _=R*h := by ring
  have hsqrt : 0<Real.sqrt h := Real.sqrt_pos.mpr hh
  have hcP : IsCompact Kp := hc.image F.toLinearMap.continuous_of_finiteDimensional
  have hcvP : Convex ℝ Kp := hcv.linear_image F.toLinearMap
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have hFy : Real.sqrt h•x = s•(F f).2 := by
    unfold x y
    rw [smul_smul,smul_smul]
    congr 1
    field_simp
  have hY : ‖Real.sqrt h•x‖≤1-h := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hsqrt]
    exact (mul_le_mul_of_nonneg_left hx hsqrt.le).trans hSmall
  have hZero : (0,Real.sqrt h•x)∈Kp := by
    let q := F.symm ((0:ℝ),Real.sqrt h•x)
    have hFq : F q=((0:ℝ),Real.sqrt h•x) := F.apply_symm_apply _
    have hn := hN q
    rw [hFq] at hn
    have hq : ‖q‖≤1-h := by
      apply (sq_le_sq₀ (norm_nonneg q) (by linarith : 0≤1-h)).1
      have H' := pow_le_pow_left₀ (norm_nonneg _) hY 2
      linarith
    refine ⟨q,hinner ?_,hFq⟩
    rwa [mem_closedBall,dist_zero_right]
  have ht0 : 0≤top Kp (Real.sqrt h•x) := le_top_of_mem Kp hcP hZero
  have hq0 : 0≤s*(F f).1 := by
    rw [canonicalAxisCoordinates_fst e he f]
    exact mul_nonneg hs0.le hDot
  have hLt : top Kp (Real.sqrt h•x)<s*(F f).1 := by
    by_contra! hn
    have hm := vertical_between_zero_top_mem Kp hcP hcvP hZero hq0 hn
    rw [hFy] at hm
    have hFsf : F (s•f)=(s*(F f).1,s•(F f).2) := by
      rw [map_smul]
      rfl
    rw [←hFsf] at hm
    obtain ⟨q,hq,hFq⟩ := hm
    exact hMissing (F.injective hFq ▸ hq)
  have ht2 : (top Kp (Real.sqrt h•x))^2<(s*(F f).1)^2 :=
    (sq_lt_sq₀ ht0 hq0).2 hLt
  let p := axisTopPoint K e he h x
  have hFp : F p=(top Kp (Real.sqrt h•x),Real.sqrt h•x) := by
    unfold p axisTopPoint
    exact F.apply_symm_apply _
  have hpN := hN p
  rw [hFp] at hpN
  have hfN := hN f
  rw [hf] at hfN
  have hsN : ‖s•(F f).2‖^2=s^2*‖(F f).2‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs0,mul_pow]
  have hp2 : ‖p‖^2<s^2 := by
    change (top Kp (Real.sqrt h•x))^2+‖Real.sqrt h•x‖^2=‖p‖^2 at hpN
    have hnorm : ‖Real.sqrt h•x‖^2=s^2*‖(F f).2‖^2 := hFy ▸ hsN
    rw [hnorm] at hpN
    nlinarith [congrArg (fun z:ℝ=>s^2*z) hfN]
  refine ⟨hx,hxy,?_⟩
  change (‖p‖^2-1)/(2*h)< -τ+τ^2*h/2
  apply (div_lt_iff₀ (show 0<2*h by positivity)).2
  unfold s at hp2
  nlinarith only [hp2]

#print axioms missing_radial_direction_axis_top
end OutwardTopGraph
