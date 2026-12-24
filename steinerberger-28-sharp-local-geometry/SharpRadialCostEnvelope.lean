/- SPDX-License-Identifier: MIT -/
import SharpRadialPowerOptimal
import SharpLocalVarianceEnvelope
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar OutwardTopGraph

def radialCostRatio (u:ℝ→ℝ) (K:Set E) : ℝ :=
  radialCostDefect u K / unitHausdorff K ^ (((Module.finrank ℝ E:ℝ)+3)/2)

def localRadialCostValues (P:Set E→Prop) (u:ℝ→ℝ) (ρ:ℝ) : Set ℝ :=
  {v | ∃ K:Set E, Convex ℝ K ∧ (volume:Measure E) (closedBall 0 1)=volume K ∧ P K ∧
    0<unitHausdorff K ∧ unitHausdorff K≤ρ ∧ v=radialCostRatio u K}

def localRadialCostEnvelope (P:Set E→Prop) (u:ℝ→ℝ) (ρ:ℝ) : ℝ :=
  sInf (localRadialCostValues P u ρ)

/-- Exact local variational infimum for any constraint on competitors which
contains all equal-volume centered convex bodies. This includes all convex
bodies and the smaller centered class. No surjectivity of the height
parameter is required. -/
theorem local_radial_cost_envelope_exact (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) (P:Set E→Prop)
    (hP:∀ K:Set E, unitAdmissible K → P K)
    {u:ℝ→ℝ} (hu:Continuous u) {l:ℝ} (hder:HasDerivAt u l 1) (hl:0<l) :
    Tendsto (localRadialCostEnvelope P u) (𝓝[>] 0)
      (𝓝 ((l/2)*outwardSharpMomentCoefficient e)) := by
  let C := (l/2)*outwardSharpMomentCoefficient e
  obtain ⟨hC,hLower,⟨L,hL,hRatio,hLim⟩⟩ := sharp_radial_cost_optimal_local_coefficient e he hd hu hder hl
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hId : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hH : Tendsto (fun h=>hausdorffDist (L h) (closedBall (0:E) 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht := hRatio.mul hId
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hPos] with h hp
    exact div_mul_cancel₀ _ hp.ne'
  have hH' : Tendsto (fun h=>unitHausdorff (L h)) (𝓝[>] 0) (𝓝 0) := by
    apply hH.congr'
    filter_upwards [hL] with h hh
    unfold unitHausdorff
    rw [hh.1.closure_eq]
  have hLim' : Tendsto (fun h=>radialCostRatio u (L h)) (𝓝[>] 0) (𝓝 C) := by
    apply hLim.congr'
    filter_upwards [hL] with h hh
    unfold radialCostRatio unitHausdorff
    rw [hh.1.closure_eq]
  have hAdm : ∀ᶠ h:ℝ in 𝓝[>] 0, unitAdmissible (L h) ∧ 0<unitHausdorff (L h) := by
    filter_upwards [hL] with h hh
    exact ⟨⟨hh.2.1,hh.2.2.2.1.symm,hh.2.2.2.2.1⟩,by unfold unitHausdorff; rw [hh.1.closure_eq]; exact hh.2.2.2.2.2⟩
  have hExists (ρ ε:ℝ) (hρ:0<ρ) (hε:0<ε) :
      ∃ v∈localRadialCostValues P u ρ,v≤C+ε := by
    have hsmall := hH'.eventually (Iio_mem_nhds hρ)
    have hclose := hLim'.eventually (Iio_mem_nhds (show C<C+ε by linarith))
    have hAll : ∀ᶠ t:ℝ in 𝓝[>] 0,
        unitAdmissible (L t) ∧ 0<unitHausdorff (L t) ∧ unitHausdorff (L t)<ρ ∧
        radialCostRatio u (L t)<C+ε := by
      filter_upwards [hAdm,hsmall,hclose] with t ha hh hr
      exact ⟨ha.1,ha.2,hh,hr⟩
    obtain ⟨t,ha,hp,hh,hr⟩ := hAll.exists
    exact ⟨radialCostRatio u (L t),⟨L t,ha.1,ha.2.1,hP _ ha,hp,hh.le,rfl⟩,hr.le⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hL := hLower (ε/2) (by positivity)
  have hLp : ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) (closedBall 0 1)=volume K → unitHausdorff K=h →
      C-ε/2≤radialCostRatio u K := by
    filter_upwards [hL] with h hh
    intro K hcv hV hH
    have hb := hh K hcv hV hH
    unfold radialCostRatio
    rw [hH]
    exact hb
  obtain ⟨δ,hδ,hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hLp
  have hp : ∀ᶠ ρ:ℝ in 𝓝[>] 0, 0<ρ := self_mem_nhdsWithin
  have hs : ∀ᶠ ρ:ℝ in 𝓝[>] 0, ρ<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with ρ hρ hρδ
  have hbound : ∀ v∈localRadialCostValues P u ρ,C-ε/2≤v := by
    rintro v ⟨K,hcv,hV,_,hp,hH,rfl⟩
    exact hδsub ⟨hp,hH.trans_lt hρδ⟩ K hcv hV rfl
  obtain ⟨v,hv,hvle⟩ := hExists ρ (ε/2) hρ (by positivity)
  have hne : (localRadialCostValues P u ρ).Nonempty := ⟨v,hv⟩
  have hbb : BddBelow (localRadialCostValues P u ρ) := ⟨C-ε/2,hbound⟩
  have hlo : C-ε/2≤localRadialCostEnvelope P u ρ := le_csInf hne hbound
  have hhi : localRadialCostEnvelope P u ρ≤C+ε/2 := (csInf_le hbb hv).trans hvle
  change dist (localRadialCostEnvelope P u ρ) C<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
end SharpMomentGeometry
#print axioms SharpMomentGeometry.local_radial_cost_envelope_exact
