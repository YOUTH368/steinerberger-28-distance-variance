/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeVertex
import SharpActualNegativeLevelShape
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph

theorem inf_image_uniform_error {X:Type*} {S:Set X} {P Q:X→ℝ} {m ε:ℝ}
    (hlow:∀ x∈S,m≤P x) (hatt:∃ x∈S,P x=m)
    (hErr:∀ x∈S,|Q x-P x|<ε) :
    m-ε≤sInf (Q '' S) ∧ sInf (Q '' S)<m+ε := by
  have hlowQ : ∀ x∈S,m-ε≤Q x := by
    intro x hx
    have hh := (abs_lt.mp (hErr x hx)).1
    linarith only [hh,hlow x hx]
  obtain ⟨x,hx,hpx⟩ := hatt
  have hne : (Q '' S).Nonempty := ⟨Q x,x,hx,rfl⟩
  have hb : BddBelow (Q '' S) := by
    refine ⟨m-ε,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hlowQ z hz
  constructor
  · apply le_csInf hne
    rintro y ⟨z,hz,rfl⟩
    exact hlowQ z hz
  · refine (csInf_le hb (mem_image_of_mem Q hx)).trans_lt ?_
    have hh := (abs_lt.mp (hErr x hx)).2
    linarith only [hh,hpx]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem calibrated_profile_min_on_disk (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) {R:ℝ}
    (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    (∀ x:((ℝ∙e)ᗮ), -calibratedNegativeDepth T≤calibratedRadialExcessProfile e x) ∧
    ∃ x:((ℝ∙e)ᗮ), ‖x‖≤R ∧
      ‖x‖=calibratedNegativeVertex T ∧
      calibratedRadialExcessProfile e x = -calibratedNegativeDepth T := by
  dsimp only
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : 2<T^2 := calibratedRadius_sq_gt_two hd0
  have hV := calibratedNegativeVertex_bounds hT hT2
  have hD := calibrated_negative_depth_spec hT hT2
  constructor
  · intro x
    rw [calibrated_radial_excess_formula e he hd x]
    exact hD.2.2 _ (norm_nonneg x)
  · have he0 : e≠0 := by intro h; rw [h,norm_zero] at he; norm_num at he
    have hL : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
    have hp : 0<Module.finrank ℝ ((ℝ∙e)ᗮ) := by
      have H := (ℝ∙e).finrank_add_finrank_orthogonal
      omega
    let _ : Nontrivial ((ℝ∙e)ᗮ) := Module.nontrivial_of_finrank_pos hp
    obtain ⟨x,hx⟩ := exists_norm_eq (E:=((ℝ∙e)ᗮ)) hV.1.le
    refine ⟨x,hx.le.trans (hV.2.le.trans hR),hx,?_⟩
    rw [calibrated_radial_excess_formula e he hd x,hx]
    exact hD.2.1

theorem calibrated_actual_infimum_tendsto
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (hd:2≤Module.finrank ℝ E) (R:ℝ)
    (hR:calibratedRadius (Module.finrank ℝ E:ℝ)≤R)
    (Q:∀ i,((ℝ∙e i)ᗮ)→ℝ)
    (hUniform:∀ ε:ℝ,0<ε → ∀ᶠ i in l,∀ x:((ℝ∙e i)ᗮ),‖x‖≤R →
      |Q i x-calibratedRadialExcessProfile (e i) x|<ε) :
    Tendsto (fun i=>sInf (Q i '' closedBall 0 R)) l
      (𝓝 (-calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hUniform (ε/2) (by positivity)] with i hi
  have h := calibrated_profile_min_on_disk (e i) (he i) hd hR
  obtain ⟨x,hx,_,hv⟩ := h.2
  have hB : x∈closedBall 0 R := by simpa [mem_closedBall,dist_zero_right] using hx
  have ha := inf_image_uniform_error (S:=closedBall 0 R) (P:=calibratedRadialExcessProfile (e i))
    (Q:=Q i) (fun y _=>h.1 y) ⟨x,hB,hv⟩
    (fun y hy=>hi y (by simpa [mem_closedBall,dist_zero_right] using hy))
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [ha.1,hε],by linarith only [ha.2,hε]⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.inf_image_uniform_error
#print axioms OutwardTopGraph.calibrated_profile_min_on_disk
#print axioms OutwardTopGraph.calibrated_actual_infimum_tendsto
