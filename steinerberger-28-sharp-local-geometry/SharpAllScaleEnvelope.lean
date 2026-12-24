/- SPDX-License-Identifier: MIT -/
import SharpLocalVarianceEnvelope
import SharpAffineWitnessTransport
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def scaleHausdorff (K:Set E) (a:E) (r:ℝ) : ℝ :=
  hausdorffDist (closure K) (closedBall a r)/r

def scaleVarianceRatio (K:Set E) (a:E) (r:ℝ) : ℝ :=
  ((VarianceCut.pairDistanceVariance (normalizedVolume K)-
    VarianceCut.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2) /
    (scaleHausdorff K a r)^(((Module.finrank ℝ E:ℝ)+3)/2)

def scaleAdmissible (K:Set E) (a:E) (r:ℝ) : Prop :=
  Convex ℝ K ∧ (volume:Measure E) (closedBall a r)=(volume:Measure E) K ∧
    (∫ x:E,x ∂normalizedVolume K)=a

def localScaleVarianceValues (a:E) (r ρ:ℝ) : Set ℝ :=
  {v | ∃ K:Set E,scaleAdmissible K a r ∧
    0<scaleHausdorff K a r ∧ scaleHausdorff K a r≤ρ ∧ v=scaleVarianceRatio K a r}

def localScaleVarianceEnvelope (a:E) (r ρ:ℝ) : ℝ :=
  sInf (localScaleVarianceValues a r ρ)

/-- Exact equality of local sets of dimensionless variance ratios at
arbitrary fixed center and positive radius with the unit-ball case.
Hence sharpness transfers without loss or a chosen witness scale. -/
theorem local_scale_variance_values_eq_unit (a:E) {r:ℝ} (hr:0<r) (ρ:ℝ) :
    localScaleVarianceValues a r ρ=localUnitVarianceValues E ρ := by
  ext v
  constructor
  · rintro ⟨K,⟨hcv,hV,hc⟩,hHp,hHr,rfl⟩
    have hV' : (volume:Measure E) (closedBall (∫ x:E,x ∂normalizedVolume K) r)=(volume:Measure E) K := by rw [hc]; exact hV
    obtain ⟨L,hLc,hLcv,hLV,hLcenter,hH,hVar⟩ := actual_affine_unit_normalization K hcv hr hV'
    rw [hc] at hH hVar
    have hH' : unitHausdorff L=scaleHausdorff K a r := by
      unfold unitHausdorff scaleHausdorff
      rw [hLc.closure_eq,hH]
    refine ⟨L,⟨hLcv,hLV,hLcenter⟩,hH' ▸ hHp,hH' ▸ hHr,?_⟩
    unfold scaleVarianceRatio unitVarianceRatio
    rw [hH']
    change ((ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2) / _ =
      (ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
        ConvexDistancePolar.pairDistanceVariance (unitBallProb:Measure E))/_
    rw [hVar,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  · rintro ⟨L,⟨hcv,hV,hc⟩,hHp,hHr,rfl⟩
    obtain ⟨hLaw,hVol⟩ := normalizedVolume_convex_closure L hcv
    let P := closure L
    have hVP : (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) P := hV.trans hVol.symm
    have hP0 : (volume:Measure E) P≠0 := hVP.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hPfin : (volume:Measure E) P≠∞ := hVP.symm.trans_ne measure_closedBall_lt_top.ne
    have hbP := convex_isBounded_of_positive_finite_volume P isClosed_closure.measurableSet hcv.closure hP0 hPfin
    have hPc := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbP⟩
    have hcenterP : (∫ x:E,x ∂normalizedVolume P)=0 := by change (∫ x:E,x ∂normalizedVolume (closure L))=0; rw [hLaw,hc]
    let K := (fun x:E=>a+r•x) '' P
    obtain ⟨hKc,hKcv,hKV,hKcenter,hH,hVar⟩ := affine_centered_unit_witness P hPc hcv.closure hVP hcenterP a hr
    have hH' : scaleHausdorff K a r=unitHausdorff L := by
      unfold scaleHausdorff unitHausdorff
      rw [hKc.isClosed.closure_eq,hH]
    refine ⟨K,⟨hKcv,hKV,hKcenter⟩,hH' ▸ hHp,hH' ▸ hHr,?_⟩
    unfold scaleVarianceRatio unitVarianceRatio
    rw [hH']
    change (ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
        ConvexDistancePolar.pairDistanceVariance (unitBallProb:Measure E)) / _ =
      ((ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2)/_
    rw [hVar]
    change _=(ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closure L))-
      ConvexDistancePolar.pairDistanceVariance (unitBallProb:Measure E))/_
    rw [hLaw]

/-- Conditional only on a matching actual unit witness family, the
variational infimum at every fixed positive scale tends to the exact
sharp unit coefficient in the proper dimensionless units. -/
theorem local_scale_variance_envelope_limit_of_witness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (F:ℝ→Set E)
    (hAdm:∀ᶠ t:ℝ in 𝓝[>] 0,unitAdmissible (F t))
    (hPos:∀ᶠ t:ℝ in 𝓝[>] 0,0<unitHausdorff (F t))
    (hH:Tendsto (fun t:ℝ=>unitHausdorff (F t)) (𝓝[>] 0) (𝓝 0))
    (hR:Tendsto (fun t:ℝ=>unitVarianceRatio (F t)) (𝓝[>] 0)
      (𝓝 (sharpUnitCoefficient e))) (a:E) {r:ℝ} (hr:0<r) :
    Tendsto (localScaleVarianceEnvelope a r) (𝓝[>] 0) (𝓝 (sharpUnitCoefficient e)) := by
  have H := local_unit_variance_envelope_limit_of_witness e he hd F hAdm hPos hH hR
  apply H.congr
  intro ρ
  unfold localScaleVarianceEnvelope localUnitVarianceEnvelope
  rw [local_scale_variance_values_eq_unit a hr ρ]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_scale_variance_values_eq_unit
#print axioms SharpMomentGeometry.local_scale_variance_envelope_limit_of_witness
