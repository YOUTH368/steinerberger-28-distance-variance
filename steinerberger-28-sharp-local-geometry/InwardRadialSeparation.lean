/- SPDX-License-Identifier: MIT -/
import SharpHausdorffDichotomy
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The nearest-point projection gives a separating unit normal with the
stronger support bound relative to the inner product of the exterior point,
instead of merely its norm. -/
theorem projection_support_inner_deficit (K:Set E) (hc:IsCompact K)
    (hcv:Convex ℝ K) (hne:K.Nonempty) (y:E) (hy:0 < infDist y K) :
    ∃ g:E, ‖g‖=1 ∧ ∀ z∈K, ⟪g,z⟫_ℝ≤⟪g,y⟫_ℝ-infDist y K := by
  obtain ⟨v,hv,hvDist⟩ := hc.exists_infDist_eq_dist hne y
  let δ := infDist y K
  have hδ : 0<δ := hy
  have hvN : ‖y-v‖=δ := by simpa only [δ,dist_eq_norm] using hvDist.symm
  have hmin : ‖y-v‖=⨅ z:K, ‖y-(z:E)‖ := by
    rw [hvN]
    unfold δ
    rw [Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hcv hv).mp hmin
  let g := δ⁻¹ • (y-v)
  have hgN : ‖g‖=1 := by
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hδ.le),hvN,inv_mul_cancel₀ hδ.ne']
  have hgv : ⟪g,y-v⟫_ℝ=δ := by
    unfold g
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hvN]
    field_simp
  refine ⟨g,hgN,?_⟩
  intro z hz
  have hproj' : ⟪g,z-v⟫_ℝ≤0 := by
    unfold g
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) (hproj z hz)
  rw [inner_sub_right] at hproj' hgv
  linarith

/-- A radially deficient point on the inward annulus yields a support
normal with a cut at the same height, and that normal is within
2√h of the original radial direction. -/
theorem inward_radial_deficiency_support
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hne:K.Nonempty)
    (f:E) (hf:‖f‖=1) {h τ:ℝ} (hh:0<h) (hh1:h<1)
    (hτ:0<τ) (hτ1:τ≤1)
    (hinner:closedBall (0:E) (1-h)⊆K)
    (hmiss:(1-τ*h)•f∉K) :
    ∃ g:E, ‖g‖=1 ∧ ‖g-f‖≤2*Real.sqrt h ∧
       (∀ z∈K,⟪g,z⟫_ℝ≤1-τ*h) := by
  let y := (1-τ*h)•f
  have hτh : τ*h≤h := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 hh.le
  have hyr : 0<1-τ*h := by linarith
  have hδ : 0 < infDist y K := (hc.isClosed.notMem_iff_infDist_pos hne).mp hmiss
  obtain ⟨g,hg,hsep⟩ := projection_support_inner_deficit K hc hcv hne y hδ
  have hgin : (1-h)•g∈K := hinner (by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-h),hg,mul_one])
  have hgi := hsep ((1-h)•g) hgin
  have heq : ⟪g,(1-h)•g⟫_ℝ=1-h := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hg]
    ring
  rw [heq] at hgi
  have hinnerY : ⟪g,y⟫_ℝ=(1-τ*h)*⟪g,f⟫_ℝ := by unfold y; rw [real_inner_smul_right]
  rw [hinnerY] at hgi
  have hgfpos : 0<⟪g,f⟫_ℝ := by
    by_contra! hnp
    have hp := mul_nonpos_of_nonneg_of_nonpos hyr.le hnp
    linarith
  have hgf : 1-h≤⟪g,f⟫_ℝ := by
    have hmul : (1-τ*h)*⟪g,f⟫_ℝ≤⟪g,f⟫_ℝ := by
      apply mul_le_of_le_one_left hgfpos.le
      nlinarith [mul_pos hτ hh]
    linarith
  have hgf1 : ⟪g,f⟫_ℝ≤1 := by
    have H := real_inner_le_norm g f
    simpa only [hg,hf,one_mul] using H
  have hnorm : ‖g-f‖≤2*Real.sqrt h := by
    have hsq := norm_sub_sq_real g f
    rw [hg,hf] at hsq
    have hs : (2*Real.sqrt h)^2=4*h := by rw [mul_pow,Real.sq_sqrt hh.le]; norm_num
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hs]
    linarith
  refine ⟨g,hg,hnorm,?_⟩
  intro z hz
  have H := hsep z hz
  rw [hinnerY] at H
  have hm := mul_le_mul_of_nonneg_left hgf1 hyr.le
  linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projection_support_inner_deficit
#print axioms SharpMomentGeometry.inward_radial_deficiency_support
