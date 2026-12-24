/- SPDX-License-Identifier: MIT -/
import SharpNormalizationMismatch
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Raw volume and centroid corrections are bounded by the actual symmetric
difference mass, without assuming equal volume of the raw sets. -/
theorem raw_mismatch_bounds
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (_hVol : (volume : Measure E) K≠0) {R : ℝ} (hR : 1≤R)
    (hSupp : ∀ x∈K, ‖x‖≤R) :
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let σ := (volume : Measure E).real ((K\B)∪(B\K))/V
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    |v|≤σ ∧ (σ≤1/2 → ‖a‖≤2*R*σ) := by
  dsimp only
  let μ := (volume : Measure E)
  let B := closedBall (0:E) 1
  let V := μ.real B
  let σ := μ.real ((K\B)∪(B\K))/V
  let v := μ.real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne' measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hb.measure_lt_top.ne
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hA : μ.real (K\B)=μ.real K-μ.real (K∩B) := by
    rw [show K\B=K\(K∩B) by ext x; simp,
      measureReal_sdiff inter_subset_left (hK.inter hB) hKfin]
  have hD : μ.real (B\K)=μ.real B-μ.real (K∩B) := by
    rw [show B\K=B\(K∩B) by ext x; simp,
      measureReal_sdiff inter_subset_right (hK.inter hB) hBfin]
  have hdis : Disjoint (K\B) (B\K) := Set.disjoint_left.mpr fun x h1 h2=>h1.2 h2.1
  have hmass : μ.real ((K\B)∪(B\K))=μ.real (K\B)+μ.real (B\K) := by
    unfold Measure.real
    rw [measure_union hdis (hB.diff hK),ENNReal.toReal_add
      (measure_ne_top_of_subset sdiff_subset hKfin) (measure_ne_top_of_subset sdiff_subset hBfin)]
  have hv : |v|≤σ := by
    unfold v σ
    rw [show μ.real K/V-1=(μ.real K-V)/V by field_simp,
      abs_div,abs_of_pos hV,hmass]
    apply div_le_div_of_nonneg_right _ hV.le
    apply abs_le.mpr
    constructor <;> linarith only [hA,hD, show 0≤μ.real (K\B) from ENNReal.toReal_nonneg,
      show 0≤μ.real (B\K) from ENNReal.toReal_nonneg]
  refine ⟨hv,?_⟩
  intro hσ
  have hVolreal : V/2≤μ.real K := by
    have hh := (abs_le.mp (hv.trans hσ)).1
    unfold v at hh
    have hh' := (le_div_iff₀ hV).mp (show (1:ℝ)/2≤μ.real K/V by linarith)
    linarith
  have hKraw : IntegrableOn (fun x:E=>x) K μ :=
    (continuous_id.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hBvol : μ B≠0 := (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne'
  have hBraw : IntegrableOn (fun x:E=>x) B μ :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hcent : (∫ x : E in B,x ∂μ)=0 := by
    have hc : (∫ x : E,x ∂normalizedVolume B)=0 := unitBallProb_centroid_zero
    simp only [normalizedVolume,integral_smul_measure,ENNReal.toReal_inv] at hc
    have hc' : V⁻¹ • (∫ x : E in B,x ∂μ)=0 := hc
    exact (smul_eq_zero.mp hc').resolve_left (inv_ne_zero hV.ne')
  have hKS := integral_inter_add_sdiff hB hKraw
  have hBS := integral_inter_add_sdiff hK hBraw
  rw [inter_comm B K,hcent] at hBS
  have he : (∫ x : E in K,x ∂μ)=(∫ x : E in K\B,x ∂μ)-(∫ x : E in B\K,x ∂μ) := by
    rw [←hKS, eq_neg_of_add_eq_zero_left hBS]
    abel
  have hnorm (S : Set E) (hS : MeasurableSet S) (hfin : μ S≠∞)
      (hs : ∀ x∈S, ‖x‖≤R) :
      ‖∫ x : E in S,x ∂μ‖≤R*μ.real S := by
    apply norm_setIntegral_le_of_norm_le_const_ae (lt_top_iff_ne_top.mpr hfin)
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hs x hx
  have h1 := hnorm (K\B) (hK.diff hB) (measure_ne_top_of_subset sdiff_subset hKfin)
     (fun x hx=>hSupp x hx.1)
  have h2 := hnorm (B\K) (hB.diff hK) (measure_ne_top_of_subset sdiff_subset hBfin)
     (fun x hx=> (show ‖x‖≤1 by simpa only [B,mem_closedBall,dist_zero_right] using hx.1).trans hR)
  have hraw : ‖∫ x : E in K,x ∂μ‖≤R*μ.real ((K\B)∪(B\K)) := by
    rw [he,hmass,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  change ‖∫ x : E,x ∂normalizedVolume K‖≤_
  rw [normalizedVolume,integral_smul_measure,ENNReal.toReal_inv,norm_smul,Real.norm_eq_abs]
  change |(μ.real K)⁻¹| *‖∫ x:E in K,x ∂μ‖≤2*R*σ
  rw [abs_of_nonneg (inv_nonneg.mpr (show 0≤μ.real K from ENNReal.toReal_nonneg))]
  calc
    _ ≤ (μ.real K)⁻¹*(R*μ.real ((K\B)∪(B\K))) := by gcongr
    _ ≤ (V/2)⁻¹*(R*μ.real ((K\B)∪(B\K))) := by
      gcongr
    _ = _ := by unfold σ; field_simp
end ConvexDistancePolar
#print axioms ConvexDistancePolar.raw_mismatch_bounds
