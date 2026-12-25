/- SPDX-License-Identifier: MIT -/
import GlobalInwardDepthLimit
import NegativeProfileNearMinimum
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine missing ray at asymptotically deepest threshold, positively
oriented and localized to the rescaled disk, must have projected radius
converging to the calibrated negative vertex. -/
theorem near_deepest_ray_of_localized_profile
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (f:ι→E) (hf:∀ᶠ i in l,‖f i‖=1)
    (hDot:∀ᶠ i in l,0≤⟪f i,e i⟫_ℝ)
    (τ:ι→ℝ) (hτ:Tendsto τ l (𝓝 (dimensionNegativeDepth E)))
    (hMissing:∀ᶠ i in l,(1-τ i*unitHausdorff (K i))•f i∉closure (K i))
    (hBound:∀ᶠ i in l,‖(Real.sqrt (unitHausdorff (K i)))⁻¹ • (canonicalAxisCoordinates (e i) (he i) (f i)).2‖≤10)
    (hProfile:∀ δ:ℝ,0<δ→∀ᶠ i in l,∀ x:(ℝ∙e i)ᗮ, ‖x‖≤10 →
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<δ) :
    Tendsto (fun i=>‖(Real.sqrt (unitHausdorff (K i)))⁻¹ •
      (canonicalAxisCoordinates (e i) (he i) (f i)).2‖) l
      (𝓝 (calibratedNegativeVertex (calibratedRadius (Module.finrank ℝ E:ℝ)))) := by
  let H := fun i=>unitHausdorff (K i)
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  let D := dimensionNegativeDepth E
  let c := calibratedNegativeVertex T
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hDEP : calibratedNegativeDepth T=D := calibratedNegativeDepth_dimension hd0
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hτpos := hτ.eventually (Ioi_mem_nhds hD0)
  have hτle := hτ.eventually (Iio_mem_nhds hD1)
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def,H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>Real.sqrt (H i)*10) l (𝓝 0) := by simpa using hSQ.mul_const (10:ℝ)
  have hSmallX := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hSmallH := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (D/4) (ε^2/32)
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδD : 2*δ+δ < calibratedNegativeDepth T := by
    rw [hDEP]
    have hh := min_le_left (D/4) (ε^2/32)
    linarith only [hh,hD0]
  have hδeps : Real.sqrt (2*(2*δ+δ))<ε/2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤ε/2)).1
    rw [Real.sq_sqrt (by positivity)]
    have hh := min_le_right (D/4) (ε^2/32)
    nlinarith only [hh,sq_pos_of_pos hε]
  have hτclose := hτ.eventually (Ioi_mem_nhds (show D-δ<D by linarith))
  have hTiny := hH.eventually (Iio_mem_nhds (show 0<ε/20 by positivity))
  have hSmallδ := hH.eventually (Iio_mem_nhds hδ)
  filter_upwards [hAdm,hPos,hf,hDot,hMissing,hBound,hProfile δ hδ,hSmallX,hSmallH,
    hτpos,hτle,hτclose,hTiny,hSmallδ] with i ha hp hfi hdi hm hb hPr hX hs hti ht1 htt hTiny' hSmallδ'
  let C := closure (K i)
  let y := (Real.sqrt (H i))⁻¹ • (canonicalAxisCoordinates (e i) (he i) (f i)).2
  let x := (1-τ i*H i)•y
  change 0<τ i at hti
  change τ i<1 at ht1
  change D-δ<τ i at htt
  change H i<ε/20 at hTiny'
  change H i<δ at hSmallδ'
  have hX' : Real.sqrt (H i)*10≤1-H i := by linarith
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  obtain ⟨hx,hxy,hQ⟩ := missing_radial_direction_axis_top C hc hcv (e i) (he i)
    hp hs hti ht1.le hi (f i) hfi hdi hm hX' hb
  have hτsq : (τ i)^2≤1 := by nlinarith
  have hErr : (τ i)^2*H i/2≤δ := by
    have hh := mul_le_mul_of_nonneg_right hτsq hp.le
    linarith only [hh,hSmallδ',hp]
  let Q := (‖axisTopPoint C (e i) (he i) (H i) x‖^2-1)/(2*H i)
  change Q < -τ i+(τ i)^2*H i/2 at hQ
  have hq : Q≤-calibratedNegativeDepth T+2*δ := by
    rw [hDEP]
    linarith only [hQ,htt,hErr]
  have hloc := calibrated_profile_near_minimum_radius (e i) (he i) hd x Q hδ hδD (hPr x hx) hq
  have hnorm : |‖y‖-‖x‖|≤10*H i := by
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le x y).trans hxy
  rw [Real.dist_eq]
  change |‖y‖-c|<ε
  calc
    |‖y‖-c| ≤ |‖y‖-‖x‖|+|‖x‖-c| := abs_sub_le _ _ _
    _ ≤ 10*H i+Real.sqrt (2*(2*δ+δ)) := add_le_add hnorm hloc.2
    _ < ε := by linarith only [hTiny',hδeps]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.near_deepest_ray_of_localized_profile
