/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import ConvexTwoShellProfileIndependent
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact normalized radial moment defect for equal-volume K and B, expressed
as the sum of nonnegative weighted missing and excess contributions. -/
theorem normalized_moment_defect_eq_weighted (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hV : (volume : Measure E) (closedBall (0:E) 1)=
      (volume : Measure E) K) :
    let B := closedBall (0:E) 1
    (∫ z : E, ‖z‖^2 ∂normalizedVolume K) - (∫ z : E, ‖z‖^2 ∂normalizedVolume B) =
      ((∫ z : E in B\K, 1-‖z‖^2) + (∫ z : E in K\B, ‖z‖^2-1))/
        (volume : Measure E).real B := by
  dsimp only
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let f : E → ℝ := fun z => ‖z‖^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hiK : IntegrableOn f K μ := by
    simpa only [f,dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK (0:E) R hR hKfin
  have hiB : IntegrableOn f B μ := by
    simpa only [f,dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB (0:E) 1 (Subset.rfl) hBfin
  have hKsplit := integral_inter_add_sdiff hB hiK
  have hBsplit := integral_inter_add_sdiff hK hiB
  rw [inter_comm B K] at hBsplit
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hswap : μ (B\K)=μ (K\B) := measure_sdiff_symm hB.nullMeasurableSet hK.nullMeasurableSet hV
    (measure_ne_top_of_subset inter_subset_left hBfin)
  have hI := integral_sub (integrableOn_const (C:=(1:ℝ)) hI0) (hiB.mono_set sdiff_subset)
  have hO := integral_sub (hiK.mono_set sdiff_subset) (integrableOn_const (C:=(1:ℝ)) hO0)
  have hconst : (∫ _ : E in B\K, (1:ℝ) ∂μ)=(∫ _ : E in K\B, (1:ℝ) ∂μ) := by
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,hswap]
  change (∫ z : E, f z ∂normalizedVolume K) - (∫ z : E, f z ∂normalizedVolume B) =
    ((∫ z : E in B\K, 1-f z ∂μ)+(∫ z : E in K\B, f z-1 ∂μ))/μ.real B
  rw [normalizedVolume,normalizedVolume,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul,←hV]
  change (μ.real B)⁻¹*(∫ z : E in K, f z ∂μ)-
    (μ.real B)⁻¹*(∫ z : E in B, f z ∂μ)=_
  rw [←mul_sub,←div_eq_inv_mul]
  congr 1
  linarith only [hKsplit,hBsplit,hI,hO,hconst]

/-- Any measurable subset of the missing or excess region where the radial
weight is at least c contributes at least c times its relative mass. -/
theorem normalized_moment_defect_ge_weighted_region (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hV : (volume : Measure E) (closedBall (0:E) 1)=
      (volume : Measure E) K) (T : Set E) (hT : MeasurableSet T) (c : ℝ)
    (hside : (T⊆closedBall (0:E) 1\K ∧ ∀ z∈T,c≤1-‖z‖^2) ∨
      (T⊆K\closedBall (0:E) 1 ∧ ∀ z∈T,c≤‖z‖^2-1)) :
    c*(volume : Measure E).real T/(volume : Measure E).real (closedBall (0:E) 1) ≤
      (∫ z : E, ‖z‖^2 ∂normalizedVolume K) -
        (∫ z : E, ‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)) := by
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let f : E → ℝ := fun z => ‖z‖^2
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hiK : IntegrableOn f K μ := by
    simpa only [f,dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK (0:E) R hR hKfin
  have hiB : IntegrableOn f B μ := by
    simpa only [f,dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB (0:E) 1 (Subset.rfl) hBfin
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hI : IntegrableOn (fun z : E => 1-f z) (B\K) μ :=
    (integrableOn_const hI0).sub (hiB.mono_set sdiff_subset)
  have hO : IntegrableOn (fun z : E => f z-1) (K\B) μ :=
    (hiK.mono_set sdiff_subset).sub (integrableOn_const hO0)
  have hIn : ∀ᵐ z ∂μ.restrict (B\K), 0≤1-f z := by
    filter_upwards [ae_restrict_mem (hB.diff hK)] with z hz
    have hzN : ‖z‖≤1 := by simpa only [B,Metric.mem_closedBall,dist_zero_right] using hz.1
    have hs := pow_le_pow_left₀ (norm_nonneg _) hzN 2
    dsimp [f]; linarith
  have hOn : ∀ᵐ z ∂μ.restrict (K\B), 0≤f z-1 := by
    filter_upwards [ae_restrict_mem (hK.diff hB)] with z hz
    have hzN : 1<‖z‖ := by simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le] using hz.2
    have hs := pow_le_pow_left₀ zero_le_one hzN.le 2
    dsimp [f]; linarith
  have hInon := integral_nonneg_of_ae hIn
  have hOnon := integral_nonneg_of_ae hOn
  rw [normalized_moment_defect_eq_weighted K hK hb hV]
  change c*μ.real T/μ.real B ≤ ((∫ z : E in B\K, 1-f z ∂μ)+(∫ z : E in K\B, f z-1 ∂μ))/μ.real B
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  rcases hside with ⟨hs,hw⟩|⟨hs,hw⟩
  · have hlow := setIntegral_ge_of_const_le_real hT (measure_ne_top_of_subset hs hI0) hw (hI.mono_set hs)
    have hmono := setIntegral_mono_set hI hIn (ae_of_all μ (fun _ hz => hs hz))
    change c*μ.real T≤∫ z : E in T, 1-f z ∂μ at hlow
    change (∫ z : E in T, 1-f z ∂μ)≤∫ z : E in B\K, 1-f z ∂μ at hmono
    exact (hlow.trans hmono).trans (le_add_of_nonneg_right hOnon)
  · have hlow := setIntegral_ge_of_const_le_real hT (measure_ne_top_of_subset hs hO0) hw (hO.mono_set hs)
    have hmono := setIntegral_mono_set hO hOn (ae_of_all μ (fun _ hz => hs hz))
    change c*μ.real T≤∫ z : E in T, f z-1 ∂μ at hlow
    change (∫ z : E in T, f z-1 ∂μ)≤∫ z : E in K\B, f z-1 ∂μ at hmono
    exact (hlow.trans hmono).trans (le_add_of_nonneg_left hInon)
#print axioms normalized_moment_defect_eq_weighted
#print axioms normalized_moment_defect_ge_weighted_region
end ConvexDistancePolar
