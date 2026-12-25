/- SPDX-License-Identifier: MIT -/
import NegativeRadialDepthThresholds
import NegativeRadialLevelAxisBound
import SymmetricNegativeRadialLevelAxisBound
import SymmetricActualNegativeLevelShape
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem oriented_of_short_unit_chord {e f:E} (he:‖e‖=1) (hf:‖f‖=1)
    (h:‖e-f‖<1) : 0≤⟪f,e⟫_ℝ := by
  have H := (sq_lt_sq₀ (norm_nonneg (e-f)) (show 0≤(1:ℝ) by norm_num)).2 h
  rw [norm_sub_sq_real,he,hf] at H
  rw [real_inner_comm]
  linarith

/-- The precise limiting inward depth, expressed by genuine fixed
radial-threshold tests, in the unrestricted sharp class. Above depth all
directions are present eventually; below depth a missing direction exists. -/
theorem asymptotic_optimal_global_negative_depth_thresholds
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    (∀ τ:ℝ, dimensionNegativeDepth E<τ→τ≤1→
      ∀ᶠ i in l, ∀ f:E, ‖f‖=1→(1-τ*unitHausdorff (K i))•f∈closure (K i)) ∧
    (∀ τ:ℝ,0<τ→τ<dimensionNegativeDepth E→
      ∀ᶠ i in l,∃ f:E,‖f‖=1 ∧ (1-τ*unitHausdorff (K i))•f∉closure (K i)) := by
  have hPro : ∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ := by
    intro δ hδ
    have hPr := asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hPr] with i hi
    intro x hx
    exact (hi x hx).2
  constructor
  · intro τ hτD hτ1
    have hτ := (dimension_negative_depth_positive hd).trans hτD
    have hLoc := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
    have hBound : ∀ᶠ i in l,∀ y∈projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,‖y‖≤10 := by
      filter_upwards [hLoc,hPos] with i hi hp
      rintro y ⟨f,hf,_,hm,rfl⟩
      exact negative_proj_norm_le_chord (e i) f (he i) hp (hi f hf hm)
    have hOr := no_oriented_negative_radial_above_depth hd K hAdm hPos hH e he hτD hτ1 hBound hPro
    have hSQ : Tendsto (fun i=>Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
    have hSR : Tendsto (fun i=>10*Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by simpa [mul_comm] using hSQ.mul_const (10:ℝ)
    have hSmall := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
    filter_upwards [hLoc,hOr,hSmall] with i hi ho hs
    intro f hf
    by_contra! hm
    have hdot := oriented_of_short_unit_chord (he i) hf ((hi f hf hm).trans_lt hs)
    exact hm (ho f hf hdot)
  · intro τ hτ hτD
    have hex := exists_negative_radial_below_depth hd K hAdm hPos hH e he hτ hτD hPro
    filter_upwards [hex] with i hi
    obtain ⟨f,hf,_,hm⟩ := hi
    exact ⟨f,hf,hm⟩

/-- Same sharp global depth thresholds for centrally symmetric bodies;
the inward obstruction can be oriented into either attaining hemisphere. -/
theorem symmetric_asymptotic_optimal_global_negative_depth_thresholds
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    (∀ τ:ℝ, dimensionNegativeDepth E<τ→τ≤1→
      ∀ᶠ i in l, ∀ f:E, ‖f‖=1→(1-τ*unitHausdorff (K i))•f∈closure (K i)) ∧
    (∀ τ:ℝ,0<τ→τ<dimensionNegativeDepth E→
      ∀ᶠ i in l,∃ f:E,‖f‖=1 ∧ (1-τ*unitHausdorff (K i))•f∉closure (K i)) := by
  have hPro : ∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ := by
    intro δ hδ
    have hPr := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex 10 (by norm_num) δ hδ
    filter_upwards [hPr] with i hi
    intro x hx
    exact (hi x hx).2
  constructor
  · intro τ hτD hτ1
    have hτ := (dimension_negative_depth_positive hd).trans hτD
    have hLoc := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
    have hBound : ∀ᶠ i in l,∀ y∈projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ,‖y‖≤10 := by
      filter_upwards [hLoc,hPos] with i hi hp
      rintro y ⟨f,hf,hdot,hm,rfl⟩
      have H := hi f hf hm
      rw [projective_chord_eq_oriented (e i) f (he i) hf hdot] at H
      exact negative_proj_norm_le_chord (e i) f (he i) hp H
    have hOr := no_oriented_negative_radial_above_depth hd K hAdm hPos hH e he hτD hτ1 hBound hPro
    filter_upwards [hOr,hSym] with i ho hs
    intro f hf
    by_cases hdot : 0≤⟪f,e i⟫_ℝ
    · exact ho f hf hdot
    · have hdN : 0≤⟪-f,e i⟫_ℝ := by rw [inner_neg_left]; linarith
      have hN := ho (-f) (by simpa using hf) hdN
      have hS := originSymmetric_closure (K i) hs _ hN
      rwa [smul_neg,neg_neg] at hS
  · intro τ hτ hτD
    have hex := exists_negative_radial_below_depth hd K hAdm hPos hH e he hτ hτD hPro
    filter_upwards [hex] with i hi
    obtain ⟨f,hf,_,hm⟩ := hi
    exact ⟨f,hf,hm⟩

#print axioms oriented_of_short_unit_chord
#print axioms asymptotic_optimal_global_negative_depth_thresholds
#print axioms symmetric_asymptotic_optimal_global_negative_depth_thresholds
end SharpMomentGeometry
