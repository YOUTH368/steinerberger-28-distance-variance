/- SPDX-License-Identifier: MIT -/
import ActualTranslatedHausdorffProfile
import RadiusSupportExtrema
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem asymptotic_optimal_freeRadiusBall_profile
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R ε:ℝ) (hR:0≤R) (hε:0<ε) :
    ∀ᶠ i in l,∀ z:E,‖z‖≤R → ∀ t:ℝ, 0≤1+unitHausdorff (K i)*t →
      |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z) (1+unitHausdorff (K i)*t))/unitHausdorff (K i)
        - max (max ‖z‖ (1-⟪e i,z⟫_ℝ)-t) (max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ)+t)|≤ε := by
  have hO := asymptotic_optimal_uniformOuterSupport e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R ε hR hε
  have hI := asymptotic_optimal_uniformSupportSlack e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R ε hR hε
  filter_upwards [hAdm,hPos,hApex,hO,hI] with i ha hp hap ho hi
  obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  intro z hz t ht
  let h := unitHausdorff (K i)
  let O := bodyOuterSupport (closure (K i)) (h•z)
  let S := bodySupportSlack (closure (K i)) (h•z)
  have hOeq : (O-(1+h*t))/h=(O-1)/h-t := by
    field_simp [show h≠0 from hp.ne']
    ring
  have hSeq : (1+h*t-S)/h=(1-S)/h+t := by
    field_simp [show h≠0 from hp.ne']
    ring
  rw [hausdorffDist_closedBall_radius_eq_support_extrema (closure (K i)) hc hcv hne e₀ he₀ _ ht,
      ←max_div_div_right hp.le]
  change |max ((O-(1+h*t))/h) ((1+h*t-S)/h)-_|≤ε
  rw [hOeq,hSeq]
  apply max_error_combine
  · have H := ho z hz
    change |(O-1)/h-(max ‖z‖ (1-⟪e i,z⟫_ℝ))|≤ε at H
    rw [show (O-1)/h-t-((max ‖z‖ (1-⟪e i,z⟫_ℝ))-t)=(O-1)/h-(max ‖z‖ (1-⟪e i,z⟫_ℝ)) by ring]
    exact H
  · have H := hi z hz
    change |(1-S)/h-(max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ))|≤ε at H
    rw [show (1-S)/h+t-((max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ))+t)=(1-S)/h-(max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ)) by ring]
    exact H

theorem symmetric_asymptotic_optimal_freeRadiusBall_profile
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R ε:ℝ) (hR:0≤R) (hε:0<ε) :
    ∀ᶠ i in l,∀ z:E,‖z‖≤R → ∀ t:ℝ, 0≤1+unitHausdorff (K i)*t →
      |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z) (1+unitHausdorff (K i)*t))/unitHausdorff (K i)
        - max (max ‖z‖ (1+|⟪e i,z⟫_ℝ|)-t) (max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|)+t)|≤ε := by
  have hO := symmetric_asymptotic_optimal_uniformOuterSupport e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R ε hR hε
  have hI := symmetric_asymptotic_optimal_uniformSupportSlack e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R ε hR hε
  filter_upwards [hAdm,hPos,hApex,hO,hI] with i ha hp hap ho hi
  obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  intro z hz t ht
  let h := unitHausdorff (K i)
  let O := bodyOuterSupport (closure (K i)) (h•z)
  let S := bodySupportSlack (closure (K i)) (h•z)
  have hOeq : (O-(1+h*t))/h=(O-1)/h-t := by
    field_simp [show h≠0 from hp.ne']
    ring
  have hSeq : (1+h*t-S)/h=(1-S)/h+t := by
    field_simp [show h≠0 from hp.ne']
    ring
  rw [hausdorffDist_closedBall_radius_eq_support_extrema (closure (K i)) hc hcv hne e₀ he₀ _ ht,
      ←max_div_div_right hp.le]
  change |max ((O-(1+h*t))/h) ((1+h*t-S)/h)-_|≤ε
  rw [hOeq,hSeq]
  apply max_error_combine
  · have H := ho z hz
    change |(O-1)/h-(max ‖z‖ (1+|⟪e i,z⟫_ℝ|))|≤ε at H
    rw [show (O-1)/h-t-((max ‖z‖ (1+|⟪e i,z⟫_ℝ|))-t)=(O-1)/h-(max ‖z‖ (1+|⟪e i,z⟫_ℝ|)) by ring]
    exact H
  · have H := hi z hz
    change |(1-S)/h-(max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|))|≤ε at H
    rw [show (1-S)/h+t-((max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|))+t)=(1-S)/h-(max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|)) by ring]
    exact H

#print axioms asymptotic_optimal_freeRadiusBall_profile
#print axioms symmetric_asymptotic_optimal_freeRadiusBall_profile
end SharpMomentGeometry
