/- SPDX-License-Identifier: MIT -/
import SymmetricVarianceEnvelope
import SymmetricAffineNormalization
import SharpAllScaleEnvelope
import SharpAffineWitnessTransport
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def symmetricScaleAdmissible (K:Set E) (a:E) (r:ℝ) : Prop :=
  scaleAdmissible K a r ∧ centerSymmetric K a

def localSymmetricScaleVarianceValues (a:E) (r ρ:ℝ) : Set ℝ :=
  {v | ∃ K:Set E,symmetricScaleAdmissible K a r ∧
    0<scaleHausdorff K a r ∧ scaleHausdorff K a r≤ρ ∧ v=scaleVarianceRatio K a r}

def localSymmetricScaleVarianceEnvelope (a:E) (r ρ:ℝ) : ℝ :=
  sInf (localSymmetricScaleVarianceValues a r ρ)

/-- Exact equality of local sets of dimensionless variance ratios at
arbitrary fixed center and positive radius with the unit-ball case.
Hence sharpness transfers without loss or a chosen witness scale. -/
theorem local_symmetric_scale_variance_values_eq_unit (a:E) {r:ℝ} (hr:0<r) (ρ:ℝ) :
    localSymmetricScaleVarianceValues a r ρ=localSymmetricUnitVarianceValues E ρ := by
  ext v
  constructor
  · rintro ⟨K,⟨⟨hcv,hV,hc⟩,hsym⟩,hHp,hHr,rfl⟩
    have hV' : (volume:Measure E) (closedBall (∫ x:E,x ∂normalizedVolume K) r)=(volume:Measure E) K := by rw [hc]; exact hV
    have hsym' : centerSymmetric K (∫ x:E,x ∂normalizedVolume K) := by rw [hc]; exact hsym
    obtain ⟨L,hLc,hLcv,hLV,hLcenter,hSymL,hH,hVar⟩ := actual_symmetric_affine_unit_normalization K hcv hr hsym' hV' 
    rw [hc] at hH hVar
    have hH' : unitHausdorff L=scaleHausdorff K a r := by
      unfold unitHausdorff scaleHausdorff
      rw [hLc.closure_eq,hH]
    refine ⟨L,⟨⟨hLcv,hLV,hLcenter⟩,hSymL⟩,hH' ▸ hHp,hH' ▸ hHr,?_⟩
    unfold scaleVarianceRatio unitVarianceRatio
    rw [hH']
    change ((ConvexDistancePolar.pairDistanceVariance (normalizedVolume K)-
        ConvexDistancePolar.pairDistanceVariance (normalizedVolume (closedBall a r)))/r^2) / _ =
      (ConvexDistancePolar.pairDistanceVariance (normalizedVolume L)-
        ConvexDistancePolar.pairDistanceVariance (unitBallProb:Measure E))/_
    rw [hVar,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne')]
  · rintro ⟨L,⟨⟨hcv,hV,hc⟩,hsym⟩,hHp,hHr,rfl⟩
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
    have hsymP : originSymmetric P := originSymmetric_closure L hsym
    have hsymK : centerSymmetric K a := by
      rintro x ⟨y,hy,rfl⟩
      refine ⟨-y,hsymP y hy,?_⟩
      change a+r•(-y)=a-(a+r•y-a)
      rw [smul_neg,add_sub_cancel_left,sub_eq_add_neg]
    refine ⟨K,⟨⟨hKcv,hKV,hKcenter⟩,hsymK⟩,hH' ▸ hHp,hH' ▸ hHr,?_⟩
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
theorem local_symmetric_scale_variance_envelope_limit_of_witness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (F:ℝ→Set E)
    (hAdm:∀ᶠ t:ℝ in 𝓝[>] 0,symmetricUnitAdmissible (F t))
    (hPos:∀ᶠ t:ℝ in 𝓝[>] 0,0<unitHausdorff (F t))
    (hH:Tendsto (fun t:ℝ=>unitHausdorff (F t)) (𝓝[>] 0) (𝓝 0))
    (hR:Tendsto (fun t:ℝ=>unitVarianceRatio (F t)) (𝓝[>] 0)
      (𝓝 (2*sharpUnitCoefficient e))) (a:E) {r:ℝ} (hr:0<r) :
    Tendsto (localSymmetricScaleVarianceEnvelope a r) (𝓝[>] 0) (𝓝 (2*sharpUnitCoefficient e)) := by
  have H := local_symmetric_unit_variance_envelope_limit_of_witness e he hd F hAdm hPos hH hR
  apply H.congr
  intro ρ
  unfold localSymmetricScaleVarianceEnvelope localSymmetricUnitVarianceEnvelope
  rw [local_symmetric_scale_variance_values_eq_unit a hr ρ]

theorem local_symmetric_scale_variance_envelope_exact
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (a:E) {r:ℝ} (hr:0<r) :
    Tendsto (localSymmetricScaleVarianceEnvelope a r) (𝓝[>] 0)
      (𝓝 (2*sharpUnitCoefficient e)) := by
  apply (local_symmetric_unit_variance_envelope_exact e he hd).congr
  intro ρ
  unfold localSymmetricScaleVarianceEnvelope localSymmetricUnitVarianceEnvelope
  rw [local_symmetric_scale_variance_values_eq_unit a hr ρ]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_symmetric_scale_variance_envelope_exact
#print axioms SharpMomentGeometry.local_symmetric_scale_variance_values_eq_unit
#print axioms SharpMomentGeometry.local_symmetric_scale_variance_envelope_limit_of_witness
