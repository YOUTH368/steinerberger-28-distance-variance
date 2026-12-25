/- SPDX-License-Identifier: MIT -/
import BodySupportCore
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial point at the inner test radius in C supplies the same lower
support bound in that unit direction. -/
theorem bodySupport_lower_of_radial (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    (u : E) (hu : ‖u‖=1) (r : ℝ) (hy : r•u∈C) :
    r≤bodySupport C u := by
  have h := le_bodySupport C hc hne u hy
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at h
  simpa using h

/-- If the support in u exceeds the positive test radius, a genuine
radial point of at least that height occurs in a direction within 2√h
of u, provided C is inside the outer Hausdorff annulus. -/
theorem bodySupport_excess_direction (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    (u : E) (hu : ‖u‖=1) {h τ : ℝ} (hh : 0<h) (hh1 : h≤1)
    (hτ : 0<τ) (hout : C⊆closedBall (0:E) (1+h))
    (hEx : 1+τ*h<bodySupport C u) :
    ∃ f : E, ∃ r : ℝ, ‖f‖=1 ∧ 1+τ*h≤r ∧ r•f∈C ∧ ‖u-f‖≤2*Real.sqrt h := by
  obtain ⟨z,hz,he,_⟩ := bodySupport_attains C hc hne u
  have hzinner : 1+τ*h<⟪u,z⟫_ℝ := he ▸ hEx
  have hzn := real_inner_le_norm u z
  rw [hu,one_mul] at hzn
  let r := ‖z‖
  have hr : 0<r := by
    unfold r
    linarith [mul_pos hτ hh]
  have hrLower : 1+τ*h≤r := (hzinner.trans_le hzn).le
  have hrUpper : r≤1+h := by
    have h := hout hz
    simpa only [r,mem_closedBall,dist_zero_right] using h
  let f := r⁻¹•z
  have hf : ‖f‖=1 := by
    unfold f
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    change r⁻¹*r=1
    exact inv_mul_cancel₀ hr.ne'
  have hfz : r•f=z := by
    unfold f
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have huf : r*⟪u,f⟫_ℝ=⟪u,z⟫_ℝ := by
    rw [←real_inner_smul_right,hfz]
  have hBound : (1-h)*r≤1 := by
    calc
      _≤(1-h)*(1+h) := mul_le_mul_of_nonneg_left hrUpper (by linarith)
      _≤1 := by nlinarith [sq_nonneg h]
  have huf0 : 1-h≤⟪u,f⟫_ℝ := by
    have hMul : (1-h)*r≤⟪u,f⟫_ℝ*r := by
      rw [mul_comm ⟪u,f⟫_ℝ r,huf]
      linarith [mul_pos hτ hh]
    exact le_of_mul_le_mul_right hMul hr
  have hsq := norm_sub_sq_real u f
  rw [hu,hf] at hsq
  have hs : (2*Real.sqrt h)^2=4*h := by rw [mul_pow,Real.sq_sqrt hh.le]; norm_num
  have hdist : ‖u-f‖≤2*Real.sqrt h := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hs]
    linarith
  exact ⟨f,r,hf,hrLower,hfz ▸ hz,hdist⟩

/-- Convert a Hausdorff-radius threshold into a fixed-angle condition. -/
theorem ten_sqrt_eventually_small {ι : Type*} {l : Filter ι} (h : ι→ℝ)
    (_hPos : ∀ᶠ i in l,0<h i) (hH : Tendsto h l (𝓝 0))
    (ρ : ℝ) (hρ : 0<ρ) :
    ∀ᶠ i in l,10*Real.sqrt (h i)<ρ := by
  have hs : Tendsto (fun i=>10*Real.sqrt (h i)) l (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hH
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      (show Tendsto (fun _ : ι=>(10:ℝ)) l (𝓝 10) from tendsto_const_nhds).mul hh
  exact hs.eventually (Iio_mem_nhds hρ)

#print axioms bodySupport_lower_of_radial
#print axioms bodySupport_excess_direction
end SharpMomentGeometry
