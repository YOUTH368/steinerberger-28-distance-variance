/- SPDX-License-Identifier: MIT -/
import SolidAngleLimitScalar
import NegativeProjectedExactSandwichActual
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact annular inclusions at fixed positive level margins yield
the normalized Haar volume limit for the genuine inward-deficiency
unit-ball sector in any dimension d≥2. -/
theorem normalizedNegativeRayConeVolume_tendsto_of_sandwich
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    {τ:ℝ} (hτ:0<τ)
    (hτD:τ<calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ)))
    (hSand:∀ η:ℝ,0<η→0<τ-η→τ+η<calibratedNegativeDepth (calibratedRadius (Module.finrank ℝ E:ℝ))→
      ∀ᶠ i in l, let h := unitHausdorff (K i)
        let s := 1-τ*h
        let T := calibratedRadius (Module.finrank ℝ E:ℝ)
        radialAnnulus (calibratedNegativeInnerRadius T (τ+η)/s)
          (calibratedNegativeOuterRadius T (τ+η)/s) ⊆
          projectedNegativeRadialSet (closure (K i)) (e i) (he i) h τ ∧
        projectedNegativeRadialSet (closure (K i)) (e i) (he i) h τ ⊆
          radialAnnulus (calibratedNegativeInnerRadius T (τ-η)/s)
            (calibratedNegativeOuterRadius T (τ-η)/s)) :
    Tendsto (fun i=>normalizedNegativeRayConeVolume (closure (K i)) (e i)
      (unitHausdorff (K i)) τ) l
      (𝓝 (coneLeadingCoefficient (Module.finrank ℝ E-1)
        (calibratedRadius (Module.finrank ℝ E:ℝ)) τ)) := by
  let H := fun i=>unitHausdorff (K i)
  let m := Module.finrank ℝ E-1
  let d:ℝ := Module.finrank ℝ E
  let T := calibratedRadius d
  have hd0 : 0<d := by unfold d; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : 2<T^2 := calibratedRadius_sq_gt_two hd0
  have hRank : ∀ i, Module.finrank ℝ ((ℝ∙e i)ᗮ)=m := by
    intro i
    have hei : e i≠0 := by intro h; have hh := he i; rw [h,norm_zero] at hh; norm_num at hh
    have hLdim : Module.finrank ℝ (ℝ∙e i)=1 := finrank_span_singleton hei
    have H' := (ℝ∙e i).finrank_add_finrank_orthogonal
    unfold m
    omega
  have hS : Tendsto (fun i=>1-τ*H i) l (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (hH.const_mul τ)
    simpa using ht
  have hSpos := hS.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η,hη,hηlo,hηhi,hClo,hChi⟩ := coneLeadingCoefficient_nearby m hτ hτD (show 0<ε/2 by positivity)
  let ai := calibratedNegativeInnerRadius T (τ+η)
  let bi := calibratedNegativeOuterRadius T (τ+η)
  let ao := calibratedNegativeInnerRadius T (τ-η)
  let bo := calibratedNegativeOuterRadius T (τ-η)
  have hSpecI := calibrated_negative_radial_level_radius_spec hT hT2
    (show 0<τ+η by linarith) hηhi
  have hSpecO := calibrated_negative_radial_level_radius_spec hT hT2 hηlo
    (show τ-η<calibratedNegativeDepth T by linarith only [hτD,hη])
  have hBI := rescaled_ray_radius_tendsto H hH bi τ
  have hBO := rescaled_ray_radius_tendsto H hH bo τ
  have hBIin : Tendsto (fun i=>H i*(bi/(1-τ*H i))^2) l (𝓝 0) := by
    simpa using hH.mul (hBI.pow 2)
  have hBOin : Tendsto (fun i=>H i*(bo/(1-τ*H i))^2) l (𝓝 0) := by
    simpa using hH.mul (hBO.pow 2)
  have hBIinside := hBIin.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hBOinside := hBOin.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hLo := (Metric.tendsto_nhds.1 (coneBoundCoefficients_tendsto H hH m ai bi τ).1) (ε/2) (by positivity)
  have hHi := (Metric.tendsto_nhds.1 (coneBoundCoefficients_tendsto H hH m ao bo τ).2) (ε/2) (by positivity)
  filter_upwards [hPos,hSpos,hBIinside,hBOinside,hSand η hη hηlo hηhi,hLo,hHi] with i hp hs hBI' hBO' hSand' hLo' hHi'
  let s := 1-τ*H i
  change 0<s at hs
  change radialAnnulus (ai/s) (bi/s)⊆projectedNegativeRadialSet (closure (K i)) (e i) (he i) (H i) τ ∧
    projectedNegativeRadialSet (closure (K i)) (e i) (he i) (H i) τ⊆radialAnnulus (ao/s) (bo/s) at hSand'
  change H i*(bi/s)^2<1 at hBI'
  change H i*(bo/s)^2<1 at hBO'
  have hBounds := normalizedNegativeRayConeVolume_bounds (closure (K i)) (e i) (he i) hd hp
    (div_nonneg hSpecI.1.le hs.le) (div_le_div_of_nonneg_right hSpecI.2.1.le hs.le) hBI'
    (div_nonneg hSpecO.1.le hs.le) (div_le_div_of_nonneg_right hSpecO.2.1.le hs.le) hBO'
    hSand'.1 hSand'.2
  dsimp only at hBounds
  rw [hRank i] at hBounds
  let V := normalizedNegativeRayConeVolume (closure (K i)) (e i) (H i) τ
  let L := (Real.sqrt (1-H i*(bi/s)^2))^(m+1)/(m+1)*
      (reducedRaySlope (H i) (bi/s)^m-reducedRaySlope (H i) (ai/s)^m)
  let U := 1/(m+1)*
      (reducedRaySlope (H i) (bo/s)^m-reducedRaySlope (H i) (ao/s)^m)
  change L≤V ∧ V≤U at hBounds
  rw [Real.dist_eq] at hLo' hHi' ⊢
  change |L-coneLeadingCoefficient m T (τ+η)|<ε/2 at hLo'
  change |U-coneLeadingCoefficient m T (τ-η)|<ε/2 at hHi'
  change |V-coneLeadingCoefficient m T τ|<ε
  exact abs_lt.mpr ⟨by linarith only [(abs_lt.mp hClo).1,(abs_lt.mp hLo').1,hBounds.1],
    by linarith only [(abs_lt.mp hChi).2,(abs_lt.mp hHi').2,hBounds.2]⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.normalizedNegativeRayConeVolume_tendsto_of_sandwich
