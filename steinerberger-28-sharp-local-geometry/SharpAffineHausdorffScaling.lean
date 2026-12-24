/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Metric
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affine_dist_scale (a:E) (r:ℝ) (hr:0<r) (x y:E) :
    dist (a+r•x) (a+r•y)=r*dist x y := by
  rw [dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr,←dist_eq_norm]

/-- Exact point-to-set distance scaling under any positive affinity. -/
theorem affine_infDist_scale (a:E) (r:ℝ) (hr:0<r) (S:Set E)
    (hS:S.Nonempty) (x:E) :
    infDist (a+r•x) ((fun y:E=>a+r•y) '' S)=r*infDist x S := by
  let f := fun y:E=>a+r•y
  have hIm : (f '' S).Nonempty := hS.image _
  apply le_antisymm
  · have h : infDist (f x) (f '' S)/r ≤ infDist x S := by
      apply (le_infDist hS).2
      intro y hy
      apply (div_le_iff₀ hr).2
      have hh := infDist_le_dist_of_mem (x:=f x) (show f y∈f '' S from ⟨y,hy,rfl⟩)
      change infDist (f x) (f '' S)≤dist (a+r•x) (a+r•y) at hh
      rw [affine_dist_scale a r hr x y] at hh
      simpa only [mul_comm] using hh
    have hh := (div_le_iff₀ hr).1 h
    simpa only [mul_comm] using hh
  · apply (le_infDist hIm).2
    rintro z ⟨y,hy,rfl⟩
    rw [affine_dist_scale a r hr x y]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hy) hr.le

/-- Exact Hausdorff distance scaling under any positive affinity, for
arbitrary nonempty bounded sets (no closedness premise). -/
theorem affine_hausdorffDist_scale (a:E) (r:ℝ) (hr:0<r) (S T:Set E)
    (hS:S.Nonempty) (hT:T.Nonempty) (hbS:Bornology.IsBounded S) (hbT:Bornology.IsBounded T) :
    hausdorffDist ((fun y:E=>a+r•y) '' S) ((fun y:E=>a+r•y) '' T)=r*hausdorffDist S T := by
  let f := fun y:E=>a+r•y
  have hL : LipschitzWith (Real.toNNReal r) f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ hr.le]
    exact (affine_dist_scale a r hr x y).le
  have hSb := hL.isBounded_image hbS
  have hTb := hL.isBounded_image hbT
  have hSn : (f '' S).Nonempty := hS.image _
  have hTn : (f '' T).Nonempty := hT.image _
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hS hT hbS hbT
  have hfini := hausdorffEDist_ne_top_of_nonempty_of_bounded hSn hTn hSb hTb
  have hfin' := hausdorffEDist_ne_top_of_nonempty_of_bounded hT hS hbT hbS
  have hfini' := hausdorffEDist_ne_top_of_nonempty_of_bounded hTn hSn hTb hSb
  change hausdorffDist (f '' S) (f '' T)=_
  apply le_antisymm
  · apply hausdorffDist_le_of_infDist (mul_nonneg hr.le hausdorffDist_nonneg)
    · rintro z ⟨x,hx,rfl⟩
      rw [affine_infDist_scale a r hr T hT x]
      exact mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem hx hfin) hr.le
    · rintro z ⟨x,hx,rfl⟩
      rw [affine_infDist_scale a r hr S hS x,(hausdorffDist_comm (s:=S) (t:=T))]
      exact mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem hx hfin') hr.le
  · have h : hausdorffDist S T ≤ hausdorffDist (f '' S) (f '' T)/r := by
      apply hausdorffDist_le_of_infDist (div_nonneg hausdorffDist_nonneg hr.le)
      · intro x hx
        apply (le_div_iff₀ hr).2
        have hh := infDist_le_hausdorffDist_of_mem (show f x∈f '' S from ⟨x,hx,rfl⟩) hfini
        rw [affine_infDist_scale a r hr T hT x] at hh
        simpa only [mul_comm] using hh
      · intro x hx
        apply (le_div_iff₀ hr).2
        have hh := infDist_le_hausdorffDist_of_mem (show f x∈f '' T from ⟨x,hx,rfl⟩) hfini'
        rw [affine_infDist_scale a r hr S hS x,(hausdorffDist_comm (s:=f '' T) (t:=f '' S))] at hh
        simpa only [mul_comm] using hh
    have hh := (le_div_iff₀ hr).1 h
    simpa only [mul_comm] using hh
end SharpMomentGeometry
#print axioms SharpMomentGeometry.affine_infDist_scale
#print axioms SharpMomentGeometry.affine_hausdorffDist_scale
