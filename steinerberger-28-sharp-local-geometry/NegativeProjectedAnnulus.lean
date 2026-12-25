/- SPDX-License-Identifier: MIT -/
import NegativeRadialProjectionDefs
import SharpActualNegativeLevelShape
import CalibratedNegativeRadiusContinuity
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transfer from local signed top-profile uniformity and genuine angular
localization to the full projected inward radial deficiency annulus. -/
theorem projected_negative_radial_annulus_of_localization
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<1/((Module.finrank ℝ E:ℝ)*((Module.finrank ℝ E:ℝ)+2)))
    (hBound:∀ᶠ i in l, ∀ y∈projectedNegativeRadialSet (closure (K i)) (e i) (he i)
      (unitHausdorff (K i)) τ, ‖y‖≤10)
    (hProfile:∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ) :
    Tendsto (fun i=>hausdorffDist
      (projectedNegativeRadialSet (closure (K i)) (e i) (he i) (unitHausdorff (K i)) τ)
      (radialAnnulus (calibratedNegativeInnerRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ)
        (calibratedNegativeOuterRadius (calibratedRadius (Module.finrank ℝ E:ℝ)) τ))) l (𝓝 0) := by
  let H := fun i=>unitHausdorff (K i)
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  have hd' : (2:ℝ)≤d := by unfold d; exact_mod_cast hd
  have hd0 : 0<d := by linarith
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := calibratedRadius_sq_eq hd0
  have hTle : T≤2 := by
    have H' : T^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    nlinarith
  have hτ1 : τ≤1 := by
    have hc : 1≤d*(d+2) := by nlinarith
    have hn := (div_le_one (by positivity : 0<d*(d+2))).2 hc
    exact hτD.le.trans hn
  have hτD' : τ<calibratedNegativeDepth T := by
    rw [calibratedNegativeDepth_dimension hd0]
    exact hτD
  have hτSpec := calibratedNegativeDimension_radius_spec hd0 hτ hτD
  change 0<a τ ∧ a τ<b τ ∧ b τ<T ∧ _ at hτSpec
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def,H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>Real.sqrt (H i)*10) l (𝓝 0) := by simpa using hSQ.mul_const (10:ℝ)
  have hSmallX := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hSmallH := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hTopMem := actual_axis_top_points_eventually_mem K hAdm hPos hH e he 10
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η,hη,hηlo,hηhi,hAlo,hBlo,hAhi,hBhi⟩ := calibrated_negative_radii_nearby hτ hτD' (show 0<ε/4 by positivity)
  have hηhi' : τ+η<1/(d*(d+2)) := by
    rw [←calibratedNegativeDepth_dimension hd0]
    exact hηhi
  have hηlo' : τ-η<1/(d*(d+2)) := by linarith
  have hSpecLo := calibratedNegativeDimension_radius_spec hd0 hηlo hηlo'
  have hSpecHi := calibratedNegativeDimension_radius_spec hd0 (show 0<τ+η by positivity) hηhi'
  change 0<a (τ-η) ∧ a (τ-η)<b (τ-η) ∧ b (τ-η)<T ∧ _ at hSpecLo
  change 0<a (τ+η) ∧ a (τ+η)<b (τ+η) ∧ b (τ+η)<T ∧ _ at hSpecHi
  have hPr := hProfile (η/2) (by positivity)
  have hSmallη := hH.eventually (Iio_mem_nhds hη)
  have hTiny := hH.eventually (Iio_mem_nhds (show 0<ε/80 by positivity))
  filter_upwards [hAdm,hPos,hBound,hTopMem,hSmallX,hSmallH,hPr,hSmallη,hTiny] with i ha hp hb ht hX hS hPr' hSm hTi
  change H i<ε/80 at hTi
  let C := closure (K i)
  let S := projectedNegativeRadialSet C (e i) (he i) (H i) τ
  let A : Set (ℝ∙e i)ᗮ := radialAnnulus (a τ) (b τ)
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hX' : Real.sqrt (H i)*10≤1-H i := by linarith
  have hτsq : τ^2≤1 := by nlinarith
  have hErr : τ^2*H i/2≤η/2 := by
    have H' := mul_le_mul_of_nonneg_right hτsq hp.le
    linarith only [H',hSm]
  have hOuter := projected_negative_to_local_top C hc hcv (e i) (he i) hp hS hτ hτ1 (show 0<η/2 by positivity) hi hX' hErr hb
  have hInner := local_negative_top_to_projected C hc hcv (e i) (he i) hp hS hτ hτ1 hi ho ht
  have hbd : hausdorffDist S A≤ε/2 := by
    apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hOuter y hy
      change ‖x‖≤10 ∧ (‖axisTopPoint C (e i) (he i) (H i) x‖^2-1)/(2*H i)≤ -(τ-η/2) at hx
      have hE := abs_lt.mp (hPr' x hx.1)
      have hLev : calibratedRadialExcessProfile (e i) x≤ -(τ-η) := by linarith only [hx.2,hE.1]
      have hAnn : x∈radialAnnulus (a (τ-η)) (b (τ-η)) :=
        (calibrated_radial_profile_negative_level_iff (e i) (he i) hd hηlo hηlo' x).1 hLev
      obtain ⟨z,hz,hxz⟩ := radial_annulus_clamp hτSpec.1.le hτSpec.2.1.le hSpecLo.1 hAnn
      refine ⟨z,hz,(dist_triangle y x z).trans ?_⟩
      change dist y x≤10*H i at hxy
      have hdZ : dist x z≤ε/4 := hxz.trans (max_le hAlo.le hBlo.le)
      linarith only [hxy,hdZ,hTi,hε]
    · intro z hz
      obtain ⟨x,hx,hzx⟩ := radial_annulus_clamp hSpecHi.1.le hSpecHi.2.1.le hτSpec.1 hz
      have hx10 : ‖x‖≤10 := hx.2.trans (hSpecHi.2.2.1.le.trans (hTle.trans (by norm_num)))
      have hLev := (calibrated_radial_profile_negative_level_iff (e i) (he i) hd
        (show 0<τ+η by positivity) hηhi' x).2 hx
      have hE := abs_lt.mp (hPr' x hx10)
      have hLocal : x∈localNegativeTopSet C (e i) (he i) (H i) 10 τ := by
        refine ⟨hx10,?_⟩
        linarith only [hLev,hE.2,hη]
      obtain ⟨y,hy,hxy⟩ := hInner x hLocal
      refine ⟨y,hy,(dist_triangle z x y).trans ?_⟩
      have hzX : dist z x≤ε/4 := hzx.trans (max_le hAhi.le hBhi.le)
      change dist x y≤2*10*H i at hxy
      linarith only [hzX,hxy,hTi,hε]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  exact hbd.trans_lt (by linarith)

#print axioms projected_negative_radial_annulus_of_localization
end SharpMomentGeometry
