/- SPDX-License-Identifier: MIT -/
import ActualOuterSupportProfile
import HausdorffSupportShift
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem max_error_combine {a b c d ε : ℝ}
    (ha:|a-c|≤ε) (hb:|b-d|≤ε) :
    |max a b-max c d|≤ε := by
  rw [abs_le] at ha hb ⊢
  have h1 : max a b≤max c d+ε := max_le
    (by linarith [ha.2,le_max_left c d]) (by linarith [hb.2,le_max_right c d])
  have h2 : max c d≤max a b+ε := max_le
    (by linarith [ha.1,le_max_left a b]) (by linarith [hb.1,le_max_right a b])
  exact ⟨by linarith,by linarith⟩

theorem asymptotic_optimal_translatedUnitBall_profile
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R ε:ℝ) (hR:0≤R) (hε:0<ε) :
    ∀ᶠ i in l,∀ z:E,‖z‖≤R →
      |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z) 1)/unitHausdorff (K i)
        - max (max ‖z‖ (1-⟪e i,z⟫_ℝ)) (max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ))|≤ε := by
  have hO := asymptotic_optimal_uniformOuterSupport e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R ε hR hε
  have hI := asymptotic_optimal_uniformSupportSlack e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R ε hR hε
  filter_upwards [hAdm,hPos,hApex,hO,hI] with i ha hp hap ho hi
  obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  intro z hz
  rw [hausdorffDist_closedBall_eq_support_extrema (closure (K i)) hc hcv hne e₀ he₀,←max_div_div_right hp.le]
  exact max_error_combine (ho z hz) (hi z hz)

theorem symmetric_asymptotic_optimal_translatedUnitBall_profile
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
    ∀ᶠ i in l,∀ z:E,‖z‖≤R →
      |hausdorffDist (closure (K i)) (closedBall (unitHausdorff (K i)•z) 1)/unitHausdorff (K i)
        - max (max ‖z‖ (1+|⟪e i,z⟫_ℝ|)) (max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|))|≤ε := by
  have hO := symmetric_asymptotic_optimal_uniformOuterSupport e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R ε hR hε
  have hI := symmetric_asymptotic_optimal_uniformSupportSlack e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex R ε hR hε
  filter_upwards [hAdm,hPos,hApex,hO,hI] with i ha hp hap ho hi
  obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  intro z hz
  rw [hausdorffDist_closedBall_eq_support_extrema (closure (K i)) hc hcv hne e₀ he₀,←max_div_div_right hp.le]
  exact max_error_combine (ho z hz) (hi z hz)

#print axioms asymptotic_optimal_translatedUnitBall_profile
#print axioms symmetric_asymptotic_optimal_translatedUnitBall_profile
end SharpMomentGeometry
