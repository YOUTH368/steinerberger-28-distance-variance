/- SPDX-License-Identifier: MIT -/
import SymmetricAllScaleEnvelope
import SharpCanonicalPositiveVolume
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Sharp symmetric local lower bound at every physical scale, obtained
by genuine symmetry-preserving affine normalization rather than introducing
a normalization hypothesis on the convex competitor. -/
theorem all_scale_symmetric_convex_sharp_variance_lower_uniform
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ (K:Set E) (a:E) (r:ℝ), 0<r →
      symmetricScaleAdmissible K a r → scaleHausdorff K a r=h →
      2*sharpUnitCoefficient e-ε≤scaleVarianceRatio K a r := by
  filter_upwards [symmetric_convex_sharp_variance_lower_uniform e he hd hε] with h hl
  rintro K a r hr ⟨⟨hcv,hV,hc⟩,hsym⟩ hH
  have hV' : (volume:Measure E) (closedBall (∫ x:E,x ∂normalizedVolume K) r)=(volume:Measure E) K := by rw [hc]; exact hV
  have hsym' : centerSymmetric K (∫ x:E,x ∂normalizedVolume K) := by rw [hc]; exact hsym
  obtain ⟨L,hLc,hLcv,hLV,hLcenter,hSymL,hH',hVar⟩ :=
    actual_symmetric_affine_unit_normalization K hcv hr hsym' hV'
  rw [hc] at hH' hVar
  have hHU : unitHausdorff L=h := by
    unfold unitHausdorff
    rw [hLc.closure_eq,hH']
    exact hH
  have hLower := hl L hLcv hLV hLcenter hSymL hHU
  have hCoeff : 2*sharpUnitCoefficient e =
      2*(1-((Module.finrank ℝ E:ℝ)+1)*(2*(Module.finrank ℝ E:ℝ)+1)*
        (VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb)^2/(4*(Module.finrank ℝ E:ℝ)^2))*
      (2*outwardSharpMomentCoefficient e) := by unfold sharpUnitCoefficient; ring
  rw [hCoeff]
  change _ ≤ (VarianceCut.pairDistanceVariance (normalizedVolume L)-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/h^(((Module.finrank ℝ E:ℝ)+3)/2) at hLower
  unfold scaleVarianceRatio
  rw [hH]
  change _≤((ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
      ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2)/h^_
  rw [hVar,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  exact hLower

/-- Matching compact centrally symmetric bodies at every fixed physical
center and radius. The limit uses each body's own actual Hausdorff
distance and the normalized variance. -/
theorem symmetric_sharp_variance_optimal_all_scales
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (a:E) {r:ℝ} (hr:0<r) :
    (∀ ε:ℝ,0<ε → ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E,symmetricScaleAdmissible K a r →
      scaleHausdorff K a r=h → 2*sharpUnitCoefficient e-ε≤scaleVarianceRatio K a r) ∧
    (∃ F:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0,IsCompact (F h) ∧ symmetricScaleAdmissible (F h) a r ∧
      0<scaleHausdorff (F h) a r) ∧
      Tendsto (fun h:ℝ=>scaleHausdorff (F h) a r/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h:ℝ=>scaleVarianceRatio (F h) a r) (𝓝[>] 0)
        (𝓝 (2*sharpUnitCoefficient e))) ∧
    Tendsto (localSymmetricScaleVarianceEnvelope a r) (𝓝[>] 0) (𝓝 (2*sharpUnitCoefficient e)) := by
  refine ⟨?_,?_,local_symmetric_scale_variance_envelope_exact e he hd a hr⟩
  · intro ε hε
    filter_upwards [all_scale_symmetric_convex_sharp_variance_lower_uniform e he hd hε] with h hh
    exact fun K hK hH=>hh K a r hr hK hH
  · obtain ⟨_,L,hAdm,hH,hR⟩ := symmetric_sharp_variance_optimal_local_coefficient e he hd
    let F := fun h:ℝ=>(fun x:E=>a+r•x) '' L h
    let C := closedBall (0:E) 1
    have hData : ∀ᶠ h:ℝ in 𝓝[>] 0,
      IsCompact (F h) ∧ symmetricScaleAdmissible (F h) a r ∧
      scaleHausdorff (F h) a r=hausdorffDist (L h) C ∧
      0<hausdorffDist (L h) C ∧
      scaleVarianceRatio (F h) a r =
      (VarianceCut.pairDistanceVariance (normalizedVolume (L h))-
        VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/
        (hausdorffDist (L h) C)^(((Module.finrank ℝ E:ℝ)+3)/2) := by
      filter_upwards [hAdm] with h hh
      rcases hh with ⟨hLc,hLcv,hLb,hLV,hLcenter,hLpos,hLsym⟩
      have hLcompact : IsCompact (L h) := isCompact_iff_isClosed_bounded.2 ⟨hLc,hLb⟩
      obtain ⟨hKc,hKcv,hKV,hKcenter,hKH,hKvar⟩ :=
        affine_centered_unit_witness (L h) hLcompact hLcv hLV.symm hLcenter a hr
      have hfH : scaleHausdorff (F h) a r=hausdorffDist (L h) C := by
        unfold scaleHausdorff
        rw [hKc.isClosed.closure_eq,hKH]
      have hsymF : centerSymmetric (F h) a := by
        rintro x ⟨y,hy,rfl⟩
        refine ⟨-y,hLsym y hy,?_⟩
        change a+r•(-y)=a-(a+r•y-a)
        rw [smul_neg,add_sub_cancel_left,sub_eq_add_neg]
      refine ⟨hKc,⟨⟨hKcv,hKV,hKcenter⟩,hsymF⟩,hfH,hLpos,?_⟩
      unfold scaleVarianceRatio
      rw [hfH]
      change ((ConvexDistancePolar.pairDistanceVariance (normalizedVolume (F h))-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2)/_=
        (ConvexDistancePolar.pairDistanceVariance (normalizedVolume (L h))-
          ConvexDistancePolar.pairDistanceVariance (unitBallProb : Measure E))/_
      rw [hKvar]
    refine ⟨F,?_,?_,?_⟩
    · filter_upwards [hData] with h hh
      exact ⟨hh.1,hh.2.1,hh.2.2.1 ▸ hh.2.2.2.1⟩
    · apply hH.congr'
      filter_upwards [hData] with h hh
      rw [hh.2.2.1]
    · have hCoeff : 2*sharpUnitCoefficient e =
        2*(1-((Module.finrank ℝ E:ℝ)+1)*(2*(Module.finrank ℝ E:ℝ)+1)*
          (VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb)^2/(4*(Module.finrank ℝ E:ℝ)^2))*
        (2*outwardSharpMomentCoefficient e) := by unfold sharpUnitCoefficient; ring
      rw [hCoeff]
      apply hR.congr'
      filter_upwards [hData] with h hh
      exact hh.2.2.2.2.symm

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_sharp_variance_optimal_all_scales
#print axioms SharpMomentGeometry.all_scale_symmetric_convex_sharp_variance_lower_uniform
