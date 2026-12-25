/- SPDX-License-Identifier: MIT -/
import NegativeRadialTopRay
import SharpRadialLevelAngularLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- True top graph points with inward radial deficit give a genuine missing
radial direction. The projection error is explicitly linear in h. -/
theorem axis_top_missing_radial_direction
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h τ R:ℝ} (hh:0<h) (hh2:h<1/2)
    (hτ:0<τ) (_hτ1:τ≤1)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (x:(ℝ∙e)ᗮ) (hx:‖x‖≤R)
    (hMem:axisTopPoint K e he h x∈K)
    (hTop:0≤top (axisProductBody K e he) (Real.sqrt h•x))
    (hQ:(‖axisTopPoint K e he h x‖^2-1)/(2*h)≤ -τ) :
    ∃ f:E, ‖f‖=1 ∧ 0≤⟪f,e⟫_ℝ ∧ (1-τ*h)•f∉K ∧
      ‖(Real.sqrt h)⁻¹ • (canonicalAxisCoordinates e he f).2-x‖≤2*R*h := by
  let p := axisTopPoint K e he h x
  let r := ‖p‖
  let f := r⁻¹•p
  let F := canonicalAxisCoordinates e he
  have haK : (1-h)•e∈K := by
    apply hinner
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-h),he,mul_one]
  have hExt := axis_top_point_no_radial_extension K hc hcv e he (1-h) (by linarith) haK h x
  have hr0 : 0<r := by
    by_contra! hn
    have hp0 : p=0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    apply hExt 2 (by norm_num)
    change (2:ℝ)•p∈K
    rw [hp0,smul_zero]
    change p∈K at hMem
    rwa [hp0] at hMem
  have Hdir := actual_top_direction_distance_lower K e he hh x hr0
  change ‖f‖=1 ∧ r•f=p ∧ ‖x‖/r≤‖e-f‖/Real.sqrt h at Hdir
  obtain ⟨hf,hrf,_⟩ := Hdir
  have hrlo : 1-h≤r := by
    by_contra! hn
    let s := (1-h)/r
    have hs : 1<s := (lt_div_iff₀ hr0).2 (by simpa using hn)
    apply hExt s hs
    change s•p∈K
    apply hinner
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<s)]
    change s*r≤1-h
    unfold s
    rw [div_mul_cancel₀ _ hr0.ne']
  have hrhi : r≤1+h := by
    have H := houter hMem
    rw [mem_closedBall,dist_zero_right] at H
    exact H
  have hq := (div_le_iff₀ (show 0<2*h by positivity)).1 hQ
  have hth : 0<1-τ*h := by nlinarith [mul_le_mul_of_nonneg_right _hτ1 hh.le]
  have hrτ : r<1-τ*h := by
    apply (sq_lt_sq₀ (norm_nonneg p) hth.le).1
    change r^2<(1-τ*h)^2
    have hpos : 0<τ^2*h^2 := by positivity
    change r^2-1≤-τ*(2*h) at hq
    nlinarith only [hq,hpos]
  have hMissing : (1-τ*h)•f∉K := by
    intro hK
    apply hExt ((1-τ*h)/r) ((lt_div_iff₀ hr0).2 (by simpa using hrτ))
    change ((1-τ*h)/r)•p∈K
    unfold f at hK
    rw [smul_smul,←div_eq_mul_inv] at hK
    exact hK
  have hFp : F p=(top (axisProductBody K e he) (Real.sqrt h•x),Real.sqrt h•x) := by
    unfold p axisTopPoint
    exact F.apply_symm_apply _
  have hFf : F f=r⁻¹•F p := by unfold f; rw [map_smul]
  have hdot : 0≤⟪f,e⟫_ℝ := by
    rw [←canonicalAxisCoordinates_fst e he f]
    change 0≤(F f).1
    rw [hFf,hFp]
    change 0≤r⁻¹*top (axisProductBody K e he) (Real.sqrt h•x)
    exact mul_nonneg (inv_nonneg.mpr hr0.le) hTop
  have hsc : (Real.sqrt h)⁻¹ • (F f).2 = r⁻¹ • x := by
    rw [hFf,hFp]
    change (Real.sqrt h)⁻¹ • (r⁻¹ • (Real.sqrt h • x))=r⁻¹•x
    rw [smul_smul,smul_smul]
    congr 1
    field_simp [Real.sqrt_ne_zero'.mpr hh]
  refine ⟨f,hf,hdot,hMissing,?_⟩
  change ‖(Real.sqrt h)⁻¹ • (F f).2-x‖≤2*R*h
  rw [hsc,←show (r⁻¹-1) • x=r⁻¹•x-x by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  have hAbs : |r-1|≤h := abs_le.mpr ⟨by linarith,by linarith⟩
  have hden : 1/2≤r := by linarith
  have hInv : |r⁻¹-1|≤2*h := by
    rw [show r⁻¹-1=(1-r)/r by field_simp,abs_div,abs_of_pos hr0]
    rw [abs_sub_comm]
    apply (div_le_iff₀ hr0).2
    nlinarith only [hAbs,mul_le_mul_of_nonneg_left hden (show 0≤2*h by positivity)]
  calc
    _≤(2*h)*R := mul_le_mul hInv hx (norm_nonneg _) (by positivity)
    _=2*R*h := by ring

#print axioms axis_top_missing_radial_direction
end OutwardTopGraph
