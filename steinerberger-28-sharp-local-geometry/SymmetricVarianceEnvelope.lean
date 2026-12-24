/- SPDX-License-Identifier: MIT -/
import SharpLocalVarianceEnvelope
import SymmetricVarianceOptimalCoefficient
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def symmetricUnitAdmissible (K:Set E) : Prop :=
  unitAdmissible K ∧ originSymmetric K

def localSymmetricUnitVarianceValues (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ:ℝ) : Set ℝ :=
  {v | ∃ K:Set E,symmetricUnitAdmissible K ∧ 0<unitHausdorff K ∧ unitHausdorff K≤ρ ∧
    v=unitVarianceRatio K}

def localSymmetricUnitVarianceEnvelope (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ:ℝ) : ℝ :=
  sInf (localSymmetricUnitVarianceValues E ρ)

/-- If the actual sharp coefficient is attained asymptotically by a
unit-volume centered convex witness family, the true local variational
infimum over *all* such sets tends to that exact coefficient. The local
envelope uses 0<H≤ρ, so no artificial surjectivity of the witness's H
parameter is assumed. -/
theorem local_symmetric_unit_variance_envelope_limit_of_witness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (F:ℝ→Set E)
    (hAdm:∀ᶠ t:ℝ in 𝓝[>] 0,symmetricUnitAdmissible (F t))
    (hPos:∀ᶠ t:ℝ in 𝓝[>] 0,0<unitHausdorff (F t))
    (hH:Tendsto (fun t:ℝ=>unitHausdorff (F t)) (𝓝[>] 0) (𝓝 0))
    (hR:Tendsto (fun t:ℝ=>unitVarianceRatio (F t)) (𝓝[>] 0)
      (𝓝 (2*sharpUnitCoefficient e))) :
    Tendsto (localSymmetricUnitVarianceEnvelope E) (𝓝[>] 0) (𝓝 (2*sharpUnitCoefficient e)) := by
  let C := 2*sharpUnitCoefficient e
  have hExists (ρ ε:ℝ) (hρ:0<ρ) (hε:0<ε) :
      ∃ v∈localSymmetricUnitVarianceValues E ρ,v≤C+ε := by
    have hsmall := hH.eventually (Iio_mem_nhds hρ)
    have hclose := hR.eventually (Iio_mem_nhds (show C<C+ε by linarith))
    have hAll : ∀ᶠ t:ℝ in 𝓝[>] 0,
        symmetricUnitAdmissible (F t) ∧ 0<unitHausdorff (F t) ∧ unitHausdorff (F t)<ρ ∧
        unitVarianceRatio (F t)<C+ε := by
      filter_upwards [hAdm,hPos,hsmall,hclose] with t ha hp hh hr
      exact ⟨ha,hp,hh,hr⟩
    obtain ⟨t,ha,hp,hh,hr⟩ := hAll.exists
    exact ⟨unitVarianceRatio (F t),⟨F t,ha,hp,hh.le,rfl⟩,hr.le⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hL := symmetric_convex_sharp_variance_lower_uniform e he hd (show 0<ε/2 by positivity)
  -- use the original curried theorem directly, extracting a uniform interval
  have hLp : ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, symmetricUnitAdmissible K →
      unitHausdorff K=h → C-ε/2≤unitVarianceRatio K := by
    filter_upwards [hL] with h hh
    intro K hK hH
    obtain ⟨⟨hc,hV,hcenter⟩,hSym⟩ := hK
    have hb := hh K hc hV hcenter hSym hH
    have hb' : C-ε/2≤(VarianceCut.pairDistanceVariance (normalizedVolume K)-
      VarianceCut.pairDistanceVariance (unitBallProb:Measure E) )/h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
      convert hb using 1
      unfold C sharpUnitCoefficient outwardSharpMomentCoefficient outwardVolumeRatio calibratedRadius
      ring
    unfold unitVarianceRatio
    rw [hH]
    exact hb'
  obtain ⟨δ,hδ,hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hLp
  have hp : ∀ᶠ ρ:ℝ in 𝓝[>] 0, 0<ρ := self_mem_nhdsWithin
  have hs : ∀ᶠ ρ:ℝ in 𝓝[>] 0, ρ<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with ρ hρ hρδ
  have hbound : ∀ v∈localSymmetricUnitVarianceValues E ρ,C-ε/2≤v := by
    rintro v ⟨K,hK,hp,hH,rfl⟩
    exact hδsub ⟨hp,hH.trans_lt hρδ⟩ K hK rfl
  obtain ⟨v,hv,hvle⟩ := hExists ρ (ε/2) hρ (by positivity)
  have hne : (localSymmetricUnitVarianceValues E ρ).Nonempty := ⟨v,hv⟩
  have hbb : BddBelow (localSymmetricUnitVarianceValues E ρ) := ⟨C-ε/2,hbound⟩
  have hlo : C-ε/2≤localSymmetricUnitVarianceEnvelope E ρ := le_csInf hne hbound
  have hhi : localSymmetricUnitVarianceEnvelope E ρ≤C+ε/2 := (csInf_le hbb hv).trans hvle
  change dist (localSymmetricUnitVarianceEnvelope E ρ) C<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem local_symmetric_unit_variance_envelope_exact
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    Tendsto (localSymmetricUnitVarianceEnvelope E) (𝓝[>] 0)
      (𝓝 (2*sharpUnitCoefficient e)) := by
  obtain ⟨_,F,hAdm,hHscale,hR⟩ := symmetric_sharp_variance_optimal_local_coefficient e he hd
  let B := closedBall (0:E) 1
  have hAdm' : ∀ᶠ h:ℝ in 𝓝[>] 0,symmetricUnitAdmissible (F h) := by
    filter_upwards [hAdm] with h hh
    exact ⟨⟨hh.2.1,hh.2.2.2.1.symm,hh.2.2.2.2.1⟩,hh.2.2.2.2.2.2⟩
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<unitHausdorff (F h) := by
    filter_upwards [hAdm] with h hh
    unfold unitHausdorff
    rw [hh.1.closure_eq]
    exact hh.2.2.2.2.2.1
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
      (𝓝 (2*sharpUnitCoefficient e)) := by
    have hCoeff :
        2*sharpUnitCoefficient e =
        (2*(1-((Module.finrank ℝ E:ℝ)+1)*(2*(Module.finrank ℝ E:ℝ)+1)*
          (VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb)^2/(4*(Module.finrank ℝ E:ℝ)^2)))*
        (2*outwardSharpMomentCoefficient e) := by unfold sharpUnitCoefficient; ring
    rw [hCoeff]
    change Tendsto (fun h:ℝ=>
      (VarianceCut.pairDistanceVariance (normalizedVolume (F h))-
        VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/
      (hausdorffDist (F h) B)^(((Module.finrank ℝ E:ℝ)+3)/2)) _ _ at hR
    apply hR.congr'
    filter_upwards [hAdm] with h hh
    unfold unitVarianceRatio unitHausdorff
    rw [hh.1.closure_eq]
  exact local_symmetric_unit_variance_envelope_limit_of_witness e he hd F hAdm' hPos hH0 hRatio

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_symmetric_unit_variance_envelope_exact
#print axioms SharpMomentGeometry.local_symmetric_unit_variance_envelope_limit_of_witness
