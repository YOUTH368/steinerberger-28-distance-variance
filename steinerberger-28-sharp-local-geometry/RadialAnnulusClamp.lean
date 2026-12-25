/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeRadialLevel
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FunProp
set_option warningAsError true
noncomputable section
open Set Metric
namespace OutwardTopGraph

/-- Closed transverse annulus expressed by its norm bounds. -/
def radialAnnulus {F:Type*} [Norm F] (a b:ℝ) : Set F :=
  {x | a≤‖x‖ ∧ ‖x‖≤b}

theorem continuous_negative_inner_radius (T:ℝ) :
    Continuous (calibratedNegativeInnerRadius T) := by
  unfold calibratedNegativeInnerRadius
  fun_prop

theorem continuous_negative_outer_radius (T:ℝ) :
    Continuous (calibratedNegativeOuterRadius T) := by
  unfold calibratedNegativeOuterRadius
  fun_prop

variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact radial rescaling in any real normed space, preserving the
direction and changing the norm by the desired scalar amount. -/
theorem radial_rescale_exact (y:F) {r:ℝ} (hr:0≤r) (hy:0<‖y‖) :
    ‖(r/‖y‖)•y‖=r ∧ dist y ((r/‖y‖)•y)=|‖y‖-r| := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr hy.le)]
    field_simp
  · rw [dist_eq_norm,show y-(r/‖y‖)•y=(1-r/‖y‖)•y by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs]
    rw [show 1-r/‖y‖=(‖y‖-r)/‖y‖ by field_simp,
      abs_div,abs_of_pos hy]
    field_simp

/-- Radial clamping from a source annulus of positive inner radius to a
target annulus. The distance is at most the maximum endpoint error. -/
theorem radial_annulus_clamp {a b c d:ℝ} (ha:0≤a) (hab:a≤b) (hc:0<c)
    {y:F} (hy:y∈radialAnnulus c d) :
    ∃ x:F, x∈radialAnnulus a b ∧
      dist y x≤max |a-c| |b-d| := by
  change c≤‖y‖ ∧ ‖y‖≤d at hy
  have hy0 : 0<‖y‖ := hc.trans_le hy.1
  by_cases hya : ‖y‖<a
  · obtain ⟨hn,hd⟩ := radial_rescale_exact y ha hy0
    refine ⟨(a/‖y‖)•y,?_,?_⟩
    · change a≤‖(a/‖y‖)•y‖ ∧ ‖(a/‖y‖)•y‖≤b
      rw [hn]
      exact ⟨le_rfl,hab⟩
    · rw [hd,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hya.le)]
      exact (sub_le_sub_left hy.1 a).trans ((le_abs_self _).trans (le_max_left _ _))
  · have hya' : a≤‖y‖ := le_of_not_gt hya
    by_cases hyb : b<‖y‖
    · obtain ⟨hn,hd⟩ := radial_rescale_exact y (ha.trans hab) hy0
      refine ⟨(b/‖y‖)•y,?_,?_⟩
      · change a≤‖(b/‖y‖)•y‖ ∧ ‖(b/‖y‖)•y‖≤b
        rw [hn]
        exact ⟨hab,le_rfl⟩
      · rw [hd,abs_of_nonneg (sub_nonneg.mpr hyb.le)]
        calc
          ‖y‖-b ≤ d-b := sub_le_sub_right hy.2 b
          _ ≤ |d-b| := le_abs_self _
          _ = |b-d| := abs_sub_comm _ _
          _ ≤ max |a-c| |b-d| := le_max_right _ _
    · refine ⟨y,⟨hya',le_of_not_gt hyb⟩,?_⟩
      rw [dist_self]
      exact (abs_nonneg _).trans (le_max_left _ _)

/-- A set trapped between two annuli is Hausdorff-close to the target
annulus when the outer and inner endpoint perturbations are small. -/
theorem radial_annulus_hausdorff_le_of_sandwich (S:Set F)
    {a b ai bi ao bo ε:ℝ}
    (ha:0<a) (hab:a≤b) (hai:0≤ai) (haibi:ai≤bi) (hao:0<ao)
    (hε:0≤ε)
    (hOuterLeft:|a-ao|≤ε) (hOuterRight:|b-bo|≤ε)
    (hInnerLeft:|ai-a|≤ε) (hInnerRight:|bi-b|≤ε)
    (hin:radialAnnulus ai bi⊆S) (hout:S⊆radialAnnulus ao bo) :
    hausdorffDist S (radialAnnulus a b)≤ε := by
  apply Metric.hausdorffDist_le_of_mem_dist hε
  · intro y hy
    obtain ⟨x,hx,hd⟩ := radial_annulus_clamp ha.le hab hao (hout hy)
    exact ⟨x,hx,hd.trans (max_le hOuterLeft hOuterRight)⟩
  · intro y hy
    obtain ⟨x,hx,hd⟩ := radial_annulus_clamp hai haibi ha hy
    exact ⟨x,hin hx,hd.trans (max_le hInnerLeft hInnerRight)⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.continuous_negative_inner_radius
#print axioms OutwardTopGraph.continuous_negative_outer_radius
#print axioms OutwardTopGraph.radial_rescale_exact
#print axioms OutwardTopGraph.radial_annulus_clamp
#print axioms OutwardTopGraph.radial_annulus_hausdorff_le_of_sandwich
