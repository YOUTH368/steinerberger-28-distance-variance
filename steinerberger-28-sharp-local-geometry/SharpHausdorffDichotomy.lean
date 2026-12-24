/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace ENNReal

namespace SharpMomentGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The nearest-point projection of an exterior point onto a compact convex
set yields a unit direction with support deficit at least its exact distance. -/
theorem projection_support_deficit (K : Set E) (hc : IsCompact K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (y:E) (hy : 0 < infDist y K) :
    ∃ e:E, ‖e‖=1 ∧ ∀ z∈K, ⟪e,z⟫_ℝ≤‖y‖-infDist y K := by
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
  let e := δ⁻¹ • (y-v)
  have heN : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hδ.le),hvN,inv_mul_cancel₀ hδ.ne']
  have hev : ⟪e,y-v⟫_ℝ=δ := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hvN]
    field_simp
  refine ⟨e,heN,?_⟩
  intro z hz
  have hproj' : ⟪e,z-v⟫_ℝ≤0 := by
    unfold e
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) (hproj z hz)
  rw [inner_sub_right] at hproj' hev
  calc
    ⟪e,z⟫_ℝ ≤ ⟪e,v⟫_ℝ := by linarith
    _ = ⟪e,y⟫_ℝ-δ := by linarith
    _ ≤ ‖y‖-δ := by
      have h := real_inner_le_norm e y
      rw [heN,one_mul] at h
      linarith

/-- Native Hausdorff distance between a compact convex body and the unit ball
gives the exact concentric annulus and an attaining outward or inward branch. -/
theorem compact_convex_hausdorff_annulus_dichotomy
    (K : Set E) (hc : IsCompact K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    (hpos : 0<hausdorffDist K (closedBall (0:E) 1))
    :
    let h := hausdorffDist K (closedBall (0:E) 1)
    closedBall (0:E) (1-h)⊆K ∧ K⊆closedBall (0:E) (1+h) ∧
      ((∃ e:E, ‖e‖=1 ∧ (1+h)•e∈K) ∨
       (∃ e:E, ‖e‖=1 ∧ ∀ z∈K, ⟪e,z⟫_ℝ≤1-h)) := by
  dsimp only
  let B := closedBall (0:E) 1
  let h := hausdorffDist K B
  have h₀ : 0<h := hpos
  have hBne : B.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hfin : hausdorffEDist K B≠⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hne hBne hc.isBounded hBc.isBounded
  have hfin' : hausdorffEDist B K≠⊤ := by rwa [hausdorffEDist_comm]
  have hdistK (x:E) (hx:x∈K) : infDist x B≤h :=
    infDist_le_hausdorffDist_of_mem hx hfin
  have hdistB (x:E) (hx:x∈B) : infDist x K≤h := by
    have hh := infDist_le_hausdorffDist_of_mem hx hfin'
    rw [hausdorffDist_comm] at hh
    exact hh
  have hout : K⊆closedBall (0:E) (1+h) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hBc.exists_infDist_eq_dist hBne x
    have hyN : ‖y‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hy
    have hd := hdistK x hx
    rw [hxy,dist_eq_norm] at hd
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖x‖ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hin : closedBall (0:E) (1-h)⊆K := by
    intro y hy
    by_contra hyn
    have hyN : ‖y‖≤1-h := by simpa only [mem_closedBall,dist_zero_right] using hy
    have hyPos := (hc.isClosed.notMem_iff_infDist_pos hne).mp hyn
    obtain ⟨e,he,hs⟩ := projection_support_deficit K hc hcv hne y hyPos
    have heB : e∈B := by
      change dist e 0≤1
      rw [dist_zero_right,he]
    obtain ⟨z,hz,hez⟩ := hc.exists_infDist_eq_dist hne e
    have hdist := hdistB e heB
    rw [hez,dist_eq_norm] at hdist
    have hsup := hs z hz
    have hinner : ⟪e,e-z⟫_ℝ=1-⟪e,z⟫_ℝ := by rw [inner_sub_right,real_inner_self_eq_norm_sq,he]; norm_num
    have hnorm := real_inner_le_norm e (e-z)
    rw [hinner,he,one_mul] at hnorm
    linarith
  refine ⟨hin,hout,?_⟩
  obtain ⟨x,hx,hxmax⟩ := hc.exists_isMaxOn hne (continuous_infDist_pt B).continuousOn
  obtain ⟨y,hy,hymax⟩ := hBc.exists_isMaxOn hBne (continuous_infDist_pt K).continuousOn
  have hmax : h≤max (infDist x B) (infDist y K) :=
    hausdorffDist_le_of_infDist ((infDist_nonneg : 0 ≤ infDist x B).trans (le_max_left _ _))
      (fun z hz => (hxmax hz).trans (le_max_left _ _))
      (fun z hz => (hymax hz).trans (le_max_right _ _))
  rcases le_total (infDist x B) (infDist y K) with hxy | hyx
  · have heq : infDist y K=h := le_antisymm (hdistB y hy)
      (by rwa [max_eq_right hxy] at hmax)
    have hyN : ‖y‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hy
    obtain ⟨e,he,hs⟩ := projection_support_deficit K hc hcv hne y (heq ▸ h₀)
    exact Or.inr ⟨e,he,fun z hz => by linarith [hs z hz]⟩
  · have heq : infDist x B=h := le_antisymm (hdistK x hx)
      (by rwa [max_eq_left hyx] at hmax)
    have hxN : 1<‖x‖ := by
      by_contra! hn
      have hxB : x∈B := by simpa only [B,mem_closedBall,dist_zero_right] using hn
      linarith [infDist_zero_of_mem hxB]
    let e := ‖x‖⁻¹ • x
    have hx0 : 0<‖x‖ := by linarith
    have he : ‖e‖=1 := by unfold e; rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
    have heB : e∈B := by change dist e 0≤1; rw [dist_zero_right,he]
    have hle := infDist_le_dist_of_mem heB (x:=x)
    rw [heq,dist_eq_norm] at hle
    have hnorm : ‖x-e‖=‖x‖-1 := by
      have heq : x-e=(1-‖x‖⁻¹)•x := by unfold e; rw [sub_smul,one_smul]
      rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg]
      · field_simp
      · rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ hxN.le
    rw [hnorm] at hle
    have hxUpper : ‖x‖≤1+h := by
      simpa only [mem_closedBall,dist_zero_right] using hout hx
    have hxEq : ‖x‖=1+h := by linarith
    have heq' : (1+h)•e=x := by
      rw [←hxEq]
      unfold e
      rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
    exact Or.inl ⟨e,he,heq' ▸ hx⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.projection_support_deficit
#print axioms SharpMomentGeometry.compact_convex_hausdorff_annulus_dichotomy
