/- SPDX-License-Identifier: MIT -/
import NegativeProfileNearMinimum
import RadialAnnulusClamp
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Relaxation by the uniform error includes the entire limiting vertex
sphere and confines every approximate minimum to a thin radial shell. -/
theorem negative_vertex_sphere_hausdorff (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) {R:ℝ}
    (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R)
    (Q:((ℝ∙e)ᗮ)→ℝ) {η:ℝ} (hη:0<η)
    (hTol:η+η<calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hSmall:Real.sqrt (2*(η+η))<calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hErr:∀ x,‖x‖≤R→|Q x-calibratedRadialExcessProfile e x|<η) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let c := calibratedNegativeVertex T
    let S : Set ((ℝ∙e)ᗮ) := {x|‖x‖≤R ∧ Q x≤-calibratedNegativeDepth T+η}
    let V : Set ((ℝ∙e)ᗮ) := {x|‖x‖=c}
    V.Nonempty ∧ V⊆S ∧ hausdorffDist S V≤Real.sqrt (2*(η+η)) := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let c := calibratedNegativeVertex T
  let D := calibratedNegativeDepth T
  let S : Set ((ℝ∙e)ᗮ) := {x|‖x‖≤R ∧ Q x≤-D+η}
  let V : Set ((ℝ∙e)ᗮ) := {x|‖x‖=c}
  change V.Nonempty ∧ V⊆S ∧ hausdorffDist S V≤_
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : 2<T^2 := calibratedRadius_sq_gt_two hd0
  have hV := calibratedNegativeVertex_bounds hT hT2
  have hD := calibrated_negative_depth_spec hT hT2
  have hVne : V.Nonempty := by
    obtain ⟨x,_,hx,_⟩ := (calibrated_profile_min_on_disk e he hd hR).2
    exact ⟨x,hx⟩
  have hsub : V⊆S := by
    intro x hx
    change ‖x‖=c at hx
    have hxR : ‖x‖≤R := hx.le.trans (hV.2.le.trans hR)
    have hq := hErr x hxR
    rw [calibrated_radial_excess_formula e he hd x,hx] at hq
    change |Q x-calibratedRadialValue T c|<η at hq
    have hcQ : calibratedRadialValue T c = -D := hD.2.1
    rw [hcQ] at hq
    exact ⟨hxR,by linarith only [(abs_lt.mp hq).2]⟩
  refine ⟨hVne,hsub,?_⟩
  apply Metric.hausdorffDist_le_of_mem_dist (Real.sqrt_nonneg _)
  · intro x hx
    change ‖x‖≤R ∧ Q x≤-D+η at hx
    have hloc := calibrated_profile_near_minimum_radius e he hd x (Q x) hη hTol (hErr x hx.1) hx.2
    have hxpos : 0<‖x‖ := by
      have hh := (abs_le.mp hloc.2).1
      linarith only [hh,hSmall]
    obtain ⟨hn,hdist⟩ := radial_rescale_exact x hV.1.le hxpos
    exact ⟨(c/‖x‖)•x,hn,hdist.le.trans hloc.2⟩
  · intro x hx
    exact ⟨x,hsub hx,by rw [dist_self]; exact Real.sqrt_nonneg _⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.negative_vertex_sphere_hausdorff
