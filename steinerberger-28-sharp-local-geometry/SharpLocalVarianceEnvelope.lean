/- SPDX-License-Identifier: MIT -/
import SharpAllScaleVarianceLower
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def unitHausdorff (K:Set E) : ℝ := hausdorffDist (closure K) (closedBall (0:E) 1)
def unitVarianceRatio (K:Set E) : ℝ :=
  (VarianceCut.pairDistanceVariance (normalizedVolume K)-
    VarianceCut.pairDistanceVariance (unitBallProb:Measure E)) /
    (unitHausdorff K)^(((Module.finrank ℝ E:ℝ)+3)/2)
def unitAdmissible (K:Set E) : Prop :=
  Convex ℝ K ∧ (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K ∧
    (∫ x:E,x ∂normalizedVolume K)=0

def sharpUnitCoefficient (e:E) : ℝ :=
  let d : ℝ := Module.finrank ℝ E
  let M := VarianceCut.innerSpaceMean (unitBallProb:Measure E) unitBallProb
  2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))*outwardSharpMomentCoefficient e

def localUnitVarianceValues (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ:ℝ) : Set ℝ :=
  {v | ∃ K:Set E,unitAdmissible K ∧ 0<unitHausdorff K ∧ unitHausdorff K≤ρ ∧
    v=unitVarianceRatio K}

def localUnitVarianceEnvelope (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ρ:ℝ) : ℝ :=
  sInf (localUnitVarianceValues E ρ)

/-- If the actual sharp coefficient is attained asymptotically by a
unit-volume centered convex witness family, the true local variational
infimum over *all* such sets tends to that exact coefficient. The local
envelope uses 0<H≤ρ, so no artificial surjectivity of the witness's H
parameter is assumed. -/
theorem local_unit_variance_envelope_limit_of_witness
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (F:ℝ→Set E)
    (hAdm:∀ᶠ t:ℝ in 𝓝[>] 0,unitAdmissible (F t))
    (hPos:∀ᶠ t:ℝ in 𝓝[>] 0,0<unitHausdorff (F t))
    (hH:Tendsto (fun t:ℝ=>unitHausdorff (F t)) (𝓝[>] 0) (𝓝 0))
    (hR:Tendsto (fun t:ℝ=>unitVarianceRatio (F t)) (𝓝[>] 0)
      (𝓝 (sharpUnitCoefficient e))) :
    Tendsto (localUnitVarianceEnvelope E) (𝓝[>] 0) (𝓝 (sharpUnitCoefficient e)) := by
  let C := sharpUnitCoefficient e
  have hExists (ρ ε:ℝ) (hρ:0<ρ) (hε:0<ε) :
      ∃ v∈localUnitVarianceValues E ρ,v≤C+ε := by
    have hsmall := hH.eventually (Iio_mem_nhds hρ)
    have hclose := hR.eventually (Iio_mem_nhds (show C<C+ε by linarith))
    have hAll : ∀ᶠ t:ℝ in 𝓝[>] 0,
        unitAdmissible (F t) ∧ 0<unitHausdorff (F t) ∧ unitHausdorff (F t)<ρ ∧
        unitVarianceRatio (F t)<C+ε := by
      filter_upwards [hAdm,hPos,hsmall,hclose] with t ha hp hh hr
      exact ⟨ha,hp,hh,hr⟩
    obtain ⟨t,ha,hp,hh,hr⟩ := hAll.exists
    exact ⟨unitVarianceRatio (F t),⟨F t,ha,hp,hh.le,rfl⟩,hr.le⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hL := all_convex_sharp_variance_lower_uniform e he hd (show 0<ε/2 by positivity)
  -- use the original curried theorem directly, extracting a uniform interval
  have hLp : ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, unitAdmissible K →
      unitHausdorff K=h → C-ε/2≤unitVarianceRatio K := by
    filter_upwards [hL] with h hh
    intro K hK hH
    obtain ⟨hc,hV,hcenter⟩ := hK
    have hb := hh K hc hV hcenter hH
    change C-ε/2≤(VarianceCut.pairDistanceVariance (normalizedVolume K)-
      VarianceCut.pairDistanceVariance (unitBallProb:Measure E))/h^(((Module.finrank ℝ E:ℝ)+3)/2) at hb
    unfold unitVarianceRatio
    rw [hH]
    exact hb
  obtain ⟨δ,hδ,hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hLp
  have hp : ∀ᶠ ρ:ℝ in 𝓝[>] 0, 0<ρ := self_mem_nhdsWithin
  have hs : ∀ᶠ ρ:ℝ in 𝓝[>] 0, ρ<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with ρ hρ hρδ
  have hbound : ∀ v∈localUnitVarianceValues E ρ,C-ε/2≤v := by
    rintro v ⟨K,hK,hp,hH,rfl⟩
    exact hδsub ⟨hp,hH.trans_lt hρδ⟩ K hK rfl
  obtain ⟨v,hv,hvle⟩ := hExists ρ (ε/2) hρ (by positivity)
  have hne : (localUnitVarianceValues E ρ).Nonempty := ⟨v,hv⟩
  have hbb : BddBelow (localUnitVarianceValues E ρ) := ⟨C-ε/2,hbound⟩
  have hlo : C-ε/2≤localUnitVarianceEnvelope E ρ := le_csInf hne hbound
  have hhi : localUnitVarianceEnvelope E ρ≤C+ε/2 := (csInf_le hbb hv).trans hvle
  change dist (localUnitVarianceEnvelope E ρ) C<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_unit_variance_envelope_limit_of_witness
