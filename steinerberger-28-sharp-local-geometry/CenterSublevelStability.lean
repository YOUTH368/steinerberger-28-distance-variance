/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set Metric
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex interpolation toward an interior point moves a point by at most
twice the bounding radius times the interpolation parameter. -/
theorem center_mix_geometry (x c:E) {lam R:ℝ} (hlam:0≤lam) (hlam1:lam≤1)
    (hx:‖x‖≤R) (hc:‖c‖≤R) :
    ‖(1-lam)•x+lam•c‖≤R ∧ dist x ((1-lam)•x+lam•c)≤2*R*lam := by
  let y := (1-lam)•x+lam•c
  have hy : ‖y‖≤R := by
    unfold y
    calc
      _ ≤ ‖(1-lam)•x‖+‖lam•c‖ := norm_add_le _ _
      _ = (1-lam)*‖x‖+lam*‖c‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hlam1),abs_of_nonneg hlam]
      _ ≤ (1-lam)*R+lam*R := add_le_add
        (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hlam1))
        (mul_le_mul_of_nonneg_left hc hlam)
      _ = R := by ring
  have heq : y-x=lam•(c-x) := by unfold y; module
  have hd : dist x y≤2*R*lam := by
    rw [dist_eq_norm,norm_sub_rev x y,heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam]
    have hh : ‖c-x‖≤2*R := by linarith only [norm_sub_le c x,hx,hc]
    have hm := mul_le_mul_of_nonneg_left hh hlam
    linarith only [hm]
  exact ⟨hy,hd⟩

/-- Uniform objective error on a bounded region controls the Hausdorff
distance of same-threshold sublevels when the reference function admits a
strict interior point and is convex along its interpolation segments. -/
theorem bounded_sublevel_hausdorff_of_error
    (f F:E→ℝ) (c:E) {m t R η:ℝ}
    (hm:t>m) (hR:0≤R) (hη:0≤η) (hηsmall:η≤t-m)
    (hc:‖c‖≤R) (hfc:f c≤m)
    (hconv:∀ x:E,∀ lam:ℝ,0≤lam→lam≤1→
      f ((1-lam)•x+lam•c)≤(1-lam)*f x+lam*f c)
    (hFbound:∀ x:E,F x≤t→‖x‖≤R)
    (hfbound:∀ x:E,f x≤t→‖x‖≤R)
    (herr:∀ x:E,‖x‖≤R→|F x-f x|≤η) :
    {x:E | F x≤t}.Nonempty ∧ {x:E | f x≤t}.Nonempty ∧
      hausdorffDist {x:E | F x≤t} {x:E | f x≤t}≤2*R*(η/(t-m)) := by
  let lam := η/(t-m)
  have ht : 0<t-m := sub_pos.mpr hm
  have hlam : 0≤lam := div_nonneg hη ht.le
  have hlam1 : lam≤1 := (div_le_one ht).2 hηsmall
  have hlameq : lam*(t-m)=η := div_mul_cancel₀ _ ht.ne'
  have hcF : F c≤t := by
    have he := (abs_le.mp (herr c hc)).2
    linarith only [he,hfc,hηsmall]
  refine ⟨⟨c,hcF⟩,⟨c,hfc.trans hm.le⟩,?_⟩
  change hausdorffDist {x:E|F x≤t} {x:E|f x≤t}≤2*R*lam
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (mul_nonneg (by norm_num) hR) hlam)
  · intro x hx
    change F x≤t at hx
    have hxR := hFbound x hx
    have hfx : f x≤t+η := by
      have he := (abs_le.mp (herr x hxR)).1
      linarith only [he,hx]
    let y := (1-lam)•x+lam•c
    have hgeom := center_mix_geometry x c hlam hlam1 hxR hc
    have hy : f y≤t := by
      have hcon := hconv x lam hlam hlam1
      have hmul := mul_le_mul_of_nonneg_left hfx (sub_nonneg.mpr hlam1)
      have hm' := mul_le_mul_of_nonneg_left hfc hlam
      change f y≤(1-lam)*f x+lam*f c at hcon
      nlinarith only [hcon,hmul,hm',hlameq,mul_nonneg hlam hη]
    exact ⟨y,hy,hgeom.2⟩
  · intro x hx
    change f x≤t at hx
    have hxR := hfbound x hx
    let y := (1-lam)•x+lam•c
    have hgeom := center_mix_geometry x c hlam hlam1 hxR hc
    have hy : f y≤t-η := by
      have hcon := hconv x lam hlam hlam1
      have hmul := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hlam1)
      have hm' := mul_le_mul_of_nonneg_left hfc hlam
      change f y≤(1-lam)*f x+lam*f c at hcon
      nlinarith only [hcon,hmul,hm',hlameq]
    have hFy : F y≤t := by
      have he := (abs_le.mp (herr y hgeom.1)).2
      linarith only [hy,he]
    exact ⟨y,hFy,hgeom.2⟩

#print axioms center_mix_geometry
#print axioms bounded_sublevel_hausdorff_of_error
end SharpMomentGeometry
