/- SPDX-License-Identifier: MIT -/
import NegativeProfileExtrema
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Genuine values uniformly close to the model profile have their nearly
minimal negative excess at a radius close to its unique scalar minimizer. -/
theorem calibrated_profile_near_minimum_radius (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) (x:((ℝ∙e)ᗮ)) (Q:ℝ)
    {σ η:ℝ}
    (_hη:0<η)
    (htol:σ+η<calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hErr:|Q-calibratedRadialExcessProfile e x|<η)
    (hQ:Q≤-calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ))+σ) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ‖x‖≤T ∧ |‖x‖-calibratedNegativeVertex T|≤Real.sqrt (2*(σ+η)) := by
  dsimp only
  rw [calibrated_radial_excess_formula e he hd x] at hErr
  change |Q-calibratedRadialValue (calibratedRadius (Module.finrank ℝ E:ℝ)) ‖x‖|<η at hErr
  have hh := (abs_lt.mp hErr).1
  exact calibrated_negative_near_min_radius htol (by
    linarith only [hh,hQ])

/-- Whenever actual profile values along points on a fixed transverse disk
approach the deepest possible signed excess, their radii approach the
unique calibrated vertex. No particular angular direction is selected. -/
theorem calibrated_actual_near_min_radius_tendsto
    {ι:Type*} {l:Filter ι} (e:ι→E) (he:∀ i,‖e i‖=1)
    (hd:2≤Module.finrank ℝ E) (R:ℝ)
    (Q:∀ i,((ℝ∙e i)ᗮ)→ℝ)
    (hUniform:∀ ε:ℝ,0<ε → ∀ᶠ i in l,∀ x:((ℝ∙e i)ᗮ),‖x‖≤R →
      |Q i x-calibratedRadialExcessProfile (e i) x|<ε)
    (x:∀ i,((ℝ∙e i)ᗮ)) (hx:∀ᶠ i in l,‖x i‖≤R)
    (hMin:Tendsto (fun i=>Q i (x i)) l
      (𝓝 (-calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ))))) :
    Tendsto (fun i=>‖x i‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let D := calibratedNegativeDepth T
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : 2<T^2 := calibratedRadius_sq_gt_two hd0
  have hD : 0<D := (calibrated_negative_depth_spec hT hT2).1
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (D/4) (ε^2/8)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδD : δ+δ<D := by
    have h := min_le_left (D/4) (ε^2/8)
    linarith only [h,hD]
  have hδeps : Real.sqrt (2*(δ+δ))<ε := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hε.le).1
    rw [Real.sq_sqrt (by positivity)]
    have h := min_le_right (D/4) (ε^2/8)
    nlinarith only [h,sq_pos_of_pos hε]
  have hQ := (Metric.tendsto_nhds.1 hMin) δ hδ
  filter_upwards [hUniform δ hδ,hx,hQ] with i hi hxi hqi
  rw [Real.dist_eq] at hqi ⊢
  have hq := (abs_lt.mp hqi).2
  have hh := calibrated_profile_near_minimum_radius (e i) (he i) hd (x i) (Q i (x i))
    hδ hδD (hi _ hxi) (by linarith only [hq])
  exact hh.2.trans_lt hδeps

end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_profile_near_minimum_radius
#print axioms OutwardTopGraph.calibrated_actual_near_min_radius_tendsto
