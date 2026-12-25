/- SPDX-License-Identifier: MIT -/
import NegativeProjectedExactSandwich
import NegativeRadialLevelAxisBound
import SymmetricNegativeRadialLevelAxisBound
import SymmetricActualRadialTopGraph
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact inclusion of a tightened rescaled annulus and containment in a
relaxed annulus for the genuine globally projected negative rays.
A fixed positive level margin is required. -/
theorem asymptotic_optimal_projected_negative_exact_annular_sandwich
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ η:ℝ} (hτ:0<τ) (hη:0<η) (hτlo:0<τ-η)
    (hτhi:τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ∀ᶠ i in l, let h := unitHausdorff (K i)
      let s := 1-τ*h
      let S := projectedNegativeRadialSet (closure (K i)) (e i) (he i) h τ
      radialAnnulus (calibratedNegativeInnerRadius T (τ+η)/s)
        (calibratedNegativeOuterRadius T (τ+η)/s) ⊆ S ∧
      S ⊆ radialAnnulus (calibratedNegativeInnerRadius T (τ-η)/s)
        (calibratedNegativeOuterRadius T (τ-η)/s) := by
  dsimp only
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hD : 1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))≤1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hτ1 : τ≤1 := by linarith
  have hLoc := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hPr := asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hPos hH hRatio e he hApex 10 (by norm_num) (η/2) (by positivity)
  have hTop := actual_axis_top_points_eventually_mem K hAdm hPos hH e he 10
  have hSm := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/400 by norm_num))
  have hErr := hH.eventually (Iio_mem_nhds hη)
  filter_upwards [hAdm,hPos,hLoc,hPr,hTop,hSm,hErr] with i ha hp hl hpr ht hsm herr
  obtain ⟨hc,hcv,hi,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  refine projected_negative_exact_rescaled_sandwich (closure (K i)) hc hcv (e i) (he i) hd hp hsm hτ hτ1 hη hτlo hτhi herr.le hi ?_ ?_ ?_
  · rintro y ⟨f,hf,_,hm,rfl⟩
    exact negative_proj_norm_le_chord (e i) f (he i) hp (hl f hf hm)
  · intro x hx
    exact (ht x hx).2
  · intro x hx
    exact (hpr x hx).2

/-- Exact annular inclusion for the genuine oriented hemisphere of the
symmetric antipodal sharp class. -/
theorem symmetric_asymptotic_optimal_projected_negative_exact_annular_sandwich
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    {τ η:ℝ} (hτ:0<τ) (hη:0<η) (hτlo:0<τ-η)
    (hτhi:τ+η<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    ∀ᶠ i in l, let h := unitHausdorff (K i)
      let s := 1-τ*h
      let S := projectedNegativeRadialSet (closure (K i)) (e i) (he i) h τ
      radialAnnulus (calibratedNegativeInnerRadius T (τ+η)/s)
        (calibratedNegativeOuterRadius T (τ+η)/s) ⊆ S ∧
      S ⊆ radialAnnulus (calibratedNegativeInnerRadius T (τ-η)/s)
        (calibratedNegativeOuterRadius T (τ-η)/s) := by
  dsimp only
  have hd' : (2:ℝ)≤Module.finrank ℝ E := by exact_mod_cast hd
  have hD : 1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2))≤1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hτ1 : τ≤1 := by linarith
  have hLoc := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hPr := symmetric_asymptotic_optimal_actual_radial_top_profile e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex 10 (by norm_num) (η/2) (by positivity)
  have hTop := actual_axis_top_points_eventually_mem K hAdm hPos hH e he 10
  have hSm := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/400 by norm_num))
  have hErr := hH.eventually (Iio_mem_nhds hη)
  filter_upwards [hAdm,hPos,hLoc,hPr,hTop,hSm,hErr] with i ha hp hl hpr ht hsm herr
  obtain ⟨hc,hcv,hi,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  refine projected_negative_exact_rescaled_sandwich (closure (K i)) hc hcv (e i) (he i) hd hp hsm hτ hτ1 hη hτlo hτhi herr.le hi ?_ ?_ ?_
  · rintro y ⟨f,hf,hdot,hm,rfl⟩
    have H := hl f hf hm
    rw [projective_chord_eq_oriented (e i) f (he i) hf hdot] at H
    exact negative_proj_norm_le_chord (e i) f (he i) hp H
  · intro x hx
    exact (ht x hx).2
  · intro x hx
    exact (hpr x hx).2

#print axioms asymptotic_optimal_projected_negative_exact_annular_sandwich
#print axioms symmetric_asymptotic_optimal_projected_negative_exact_annular_sandwich
end SharpMomentGeometry
