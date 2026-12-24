/- SPDX-License-Identifier: MIT -/
import SymmetricConeDiff
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real volume and absolute radial moment both double exactly for the
mirrored calibrated cone, not only in the limit. -/
theorem eventually_symmetricWitnessDiff_moments {c:ℝ} (hc:0<c) (hc2:2<c^2) (hc4:c^2≤4) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let μ := (volume:Measure ℝ).prod (volume:Measure E)
    μ.real (symmetricWitnessDiff (E:=E) c h)=2*μ.real (witnessDiff (E:=E) c h) ∧
    (∫ p:ℝ×E in symmetricWitnessDiff (E:=E) c h, |p.1^2+‖p.2‖^2-1| ∂μ)=
       2*witnessRawMoment (E:=E) c h := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),0<h := self_mem_nhdsWithin
  have hs : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),h<1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs,eventually_symmetricWitnessDiff_union (E:=E) hc hc2,
    eventually_cone_witness_annulus (E:=E) hc hc2 hc4,
    eventually_calibrated_witness (E:=E) hc hc2] with h hh hh1 hd ha hw
  dsimp only at hd ha hw ⊢
  let μ := (volume:Measure ℝ).prod (volume:Measure E)
  let S := witnessDiff (E:=E) c h
  let N := (fun p:ℝ×E=> -p) ⁻¹' S
  let B := ballSquared (E:=E) 1
  let K := calibratedConeWitness (E:=E) c h
  let f : ℝ×E→ℝ := fun p=>|p.1^2+‖p.2‖^2-1|
  have hBm : MeasurableSet B := (compact_ballSquared 1 zero_le_one).isClosed.measurableSet
  have hSm : MeasurableSet S :=
    (hw.1.isClosed.measurableSet.diff hBm).union (hBm.diff hw.1.isClosed.measurableSet)
  have hMP : MeasurePreserving (fun p:ℝ×E=> -p) μ μ := by
    exact (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.prod
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
  have hMe := (MeasurableEquiv.neg (ℝ×E)).measurableEmbedding
  have hNm : MeasurableSet N := hSm.preimage hMP.measurable
  have hSbox : S⊆Icc (-2:ℝ) 2 ×ˢ closedBall (0:E) 2 := by
    intro p hp
    have hsum : p.1^2+‖p.2‖^2≤(1+h)^2 := by
      rcases hp with H|H
      · exact ha.2 H.1
      · have hb : p.1^2+‖p.2‖^2≤(1:ℝ)^2 := H.1
        nlinarith [sq_nonneg h]
    have hsum4 : p.1^2+‖p.2‖^2≤4 := by nlinarith only [hsum,hh,hh1,mul_nonneg (show 0≤1-h by linarith) (show 0≤3+h by linarith)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_contra! hn; nlinarith [sq_nonneg ‖p.2‖]
    · by_contra! hn; nlinarith [sq_nonneg ‖p.2‖]
    · rw [mem_closedBall,dist_zero_right]
      by_contra! hn; nlinarith [sq_nonneg p.1]
  have hfin : μ S≠∞ := by
    apply measure_ne_top_of_subset hSbox
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  have hNvol : μ N=μ S := hMP.measure_preimage hSm.nullMeasurableSet
  have hfC : Continuous f := by unfold f; fun_prop
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hInt : IntegrableOn f S μ := Integrable.of_bound hfC.aestronglyMeasurable 9 (by
    filter_upwards [ae_restrict_mem hSm] with p hp
    rcases hSbox hp with ⟨h1,h2⟩
    have ha : |p.1|≤2 := abs_le.mpr h1
    have h2' : ‖p.2‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using h2
    have hp1 := pow_le_pow_left₀ (abs_nonneg p.1) ha 2
    rw [sq_abs] at hp1
    have hp2 := pow_le_pow_left₀ (norm_nonneg p.2) h2' 2
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖])
  have hfNeg (p:ℝ×E) : f (-p)=f p := by
    change |(-p.1)^2+‖-p.2‖^2-1|=|p.1^2+‖p.2‖^2-1|
    rw [neg_sq,norm_neg]
  have hIntN : IntegrableOn f N μ := by
    have h := (hMP.integrableOn_comp_preimage hMe (f:=f) (s:=S)).2 hInt
    change IntegrableOn (fun p=>f (-p)) N μ at h
    simpa only [hfNeg] using h
  have hEq : (∫ p in N,f p ∂μ)=∫ p in S,f p ∂μ := by
    have h := hMP.setIntegral_preimage_emb hMe f S
    change (∫ p in N,f (-p) ∂μ)=∫ p in S,f p ∂μ at h
    simpa only [hfNeg] using h
  change μ.real (symmetricWitnessDiff c h)=2*μ.real S ∧
    (∫ p in symmetricWitnessDiff c h,f p ∂μ)=2*(∫ p in S,f p ∂μ)
  rw [hd.1]
  constructor
  · unfold Measure.real
    rw [measure_union hd.2 hNm,hNvol,ENNReal.toReal_add hfin hfin]
    ring
  · rw [setIntegral_union hd.2 hNm hInt hIntN,hEq]
    ring
end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_symmetricWitnessDiff_moments
