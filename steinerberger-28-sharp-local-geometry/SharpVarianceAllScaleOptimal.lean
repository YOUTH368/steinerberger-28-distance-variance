/- SPDX-License-Identifier: MIT -/
import SharpAllScaleEnvelope
import SharpVarianceOptimalCoefficient
import SharpEqualVolumeRadius
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact unit local variational-envelope limit, now unconditional:
the actual calibrated convex witness reaches the uniform all-convex
coefficient. This is the sInf over all admissible bodies with 0<H≤ρ. -/
theorem local_unit_variance_envelope_exact
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    Tendsto (localUnitVarianceEnvelope E) (𝓝[>] 0)
      (𝓝 (sharpUnitCoefficient e)) := by
  obtain ⟨_,F,hAdm,hHscale,hR⟩ := sharp_variance_optimal_local_coefficient e he hd
  let B := closedBall (0:E) 1
  have hAdm' : ∀ᶠ h:ℝ in 𝓝[>] 0,unitAdmissible (F h) := by
    filter_upwards [hAdm] with h hh
    exact ⟨hh.2.1,hh.2.2.2.1.symm,hh.2.2.2.2.1⟩
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<unitHausdorff (F h) := by
    filter_upwards [hAdm] with h hh
    unfold unitHausdorff
    rw [hh.1.closure_eq]
    exact hh.2.2.2.2.2
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hId : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hH0 : Tendsto (fun h:ℝ=>unitHausdorff (F h)) (𝓝[>] 0) (𝓝 0) := by
    have H := hHscale.mul hId
    have H' : Tendsto (fun h:ℝ=>hausdorffDist (F h) B/h*h) (𝓝[>] 0) (𝓝 0) := by simpa using H
    apply H'.congr'
    filter_upwards [hAdm,hp] with h hh hz
    unfold unitHausdorff
    rw [hh.1.closure_eq,div_mul_cancel₀ _ hz.ne']
  have hRatio : Tendsto (fun h:ℝ=>unitVarianceRatio (F h)) (𝓝[>] 0)
      (𝓝 (sharpUnitCoefficient e)) := by
    change Tendsto (fun h:ℝ=>
      (VarianceCut.pairDistanceVariance (normalizedVolume (F h))-
        VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/
      (hausdorffDist (F h) B)^(((Module.finrank ℝ E:ℝ)+3)/2)) _ (𝓝 (sharpUnitCoefficient e)) at hR
    apply hR.congr'
    filter_upwards [hAdm] with h hh
    unfold unitVarianceRatio unitHausdorff
    rw [hh.1.closure_eq]
  exact local_unit_variance_envelope_limit_of_witness e he hd F hAdm' hPos hH0 hRatio

/-- Exact local variational-envelope limit for any fixed center and
positive radius, in dimensionless Hausdorff/variance units. -/
theorem local_scale_variance_envelope_exact
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (a:E) {r:ℝ} (hr:0<r) :
    Tendsto (localScaleVarianceEnvelope a r) (𝓝[>] 0)
      (𝓝 (sharpUnitCoefficient e)) := by
  apply (local_unit_variance_envelope_exact e he hd).congr
  intro ρ
  unfold localScaleVarianceEnvelope localUnitVarianceEnvelope
  rw [local_scale_variance_values_eq_unit a hr ρ]

/-- Full sharp local theorem at arbitrary center and positive equal-volume
radius: uniform lower bound over all convex competitors, a matching
actual compact convex family, and the exact variational-envelope limit.
All quantities are dimensionless; no geometric or analytic assumptions
beyond the stated actual convex-body admissibility conditions. -/
theorem sharp_variance_optimal_all_scales
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (a:E) {r:ℝ} (hr:0<r) :
    (∀ ε:ℝ,0<ε → ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E,scaleAdmissible K a r →
      scaleHausdorff K a r=h → sharpUnitCoefficient e-ε≤scaleVarianceRatio K a r) ∧
    (∃ F:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0,IsCompact (F h) ∧ scaleAdmissible (F h) a r ∧
      0<scaleHausdorff (F h) a r) ∧
      Tendsto (fun h:ℝ=>scaleHausdorff (F h) a r/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h:ℝ=>scaleVarianceRatio (F h) a r) (𝓝[>] 0)
        (𝓝 (sharpUnitCoefficient e))) ∧
    Tendsto (localScaleVarianceEnvelope a r) (𝓝[>] 0) (𝓝 (sharpUnitCoefficient e)) := by
  refine ⟨?_,?_,local_scale_variance_envelope_exact e he hd a hr⟩
  · intro ε hε
    filter_upwards [all_scale_convex_sharp_variance_lower_uniform e he hd hε] with h hh
    rintro K ⟨hcv,hV,hc⟩ hH
    have hV' : (volume:Measure E) (closedBall (∫ x:E,x ∂normalizedVolume K) r)=(volume:Measure E) K := by rw [hc]; exact hV
    have hH' : hausdorffDist (closure K) (closedBall (∫ x:E,x ∂normalizedVolume K) r)/r=h := by
      rw [hc]; exact hH
    have hl := hh K hcv r hr hV' hH'
    rw [hc] at hl
    unfold scaleVarianceRatio
    rw [hH]
    exact hl
  · obtain ⟨_,L,hAdm,hH,hR⟩ := sharp_variance_optimal_local_coefficient e he hd
    let F := fun h:ℝ=>(fun x:E=>a+r•x) '' L h
    let C := closedBall (0:E) 1
    have hData : ∀ᶠ h:ℝ in 𝓝[>] 0,
      IsCompact (F h) ∧ scaleAdmissible (F h) a r ∧
      scaleHausdorff (F h) a r=hausdorffDist (L h) C ∧
      0<hausdorffDist (L h) C ∧
      scaleVarianceRatio (F h) a r =
      (VarianceCut.pairDistanceVariance (normalizedVolume (L h))-
        VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/
        (hausdorffDist (L h) C)^(((Module.finrank ℝ E:ℝ)+3)/2) := by
      filter_upwards [hAdm] with h hh
      rcases hh with ⟨hLc,hLcv,hLb,hLV,hLcenter,hLpos⟩
      have hLcompact : IsCompact (L h) := isCompact_iff_isClosed_bounded.2 ⟨hLc,hLb⟩
      obtain ⟨hKc,hKcv,hKV,hKcenter,hKH,hKvar⟩ :=
        affine_centered_unit_witness (L h) hLcompact hLcv hLV.symm hLcenter a hr
      have hfH : scaleHausdorff (F h) a r=hausdorffDist (L h) C := by
        unfold scaleHausdorff
        rw [hKc.isClosed.closure_eq,hKH]
      refine ⟨hKc,⟨hKcv,hKV,hKcenter⟩,hfH,hLpos,?_⟩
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
    · change Tendsto (fun h:ℝ=>(VarianceCut.pairDistanceVariance (normalizedVolume (L h))-
        VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/
        (hausdorffDist (L h) C)^(((Module.finrank ℝ E:ℝ)+3)/2)) _
        (𝓝 (sharpUnitCoefficient e)) at hR
      apply hR.congr'
      filter_upwards [hData] with h hh
      exact hh.2.2.2.2.symm

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_unit_variance_envelope_exact
#print axioms SharpMomentGeometry.local_scale_variance_envelope_exact
#print axioms SharpMomentGeometry.sharp_variance_optimal_all_scales
