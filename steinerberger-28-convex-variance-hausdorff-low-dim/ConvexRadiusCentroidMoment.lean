/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Homothetic sub-bodies force the radius at every point to be controlled by
the centered second moment. The body need not be symmetric. -/
theorem convex_centroid_radius_moment (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞)
    (x : E) (hx : x ∈ K) (t : ℝ) (ht : 0<t) (ht1 : t<1) :
    let a := ∫ z : E, z ∂normalizedVolume K
    (1-t)^Module.finrank ℝ E * t^2 * ‖x-a‖^2 ≤
      ∫ z : E, ‖z-a‖^2 ∂normalizedVolume K := by
  dsimp only
  let a := ∫ z : E, z ∂normalizedVolume K
  let μ := normalizedVolume K
  let _ : IsProbabilityMeasure μ := normalizedVolume_probability K hvol hfin
  have hb := convex_isBounded_of_positive_finite_volume K hK.measurableSet hcv hvol hfin
  let q := 1-t
  have hq : 0<q := by dsimp [q]; linarith
  let f : E → E := fun z => t • x + q • z
  let g : E → E := fun z => q⁻¹ • (z-t • x)
  have hfC : Continuous f := continuous_const.add (continuous_const.smul continuous_id)
  have hgC : Continuous g := continuous_const.smul (continuous_id.sub continuous_const)
  have hgf : ∀ z, g (f z)=z := by
    intro z
    simp [g,f,smul_smul,inv_mul_cancel₀ hq.ne']
  have hfg : ∀ z, f (g z)=z := by
    intro z
    simp [f,g,smul_smul,mul_inv_cancel₀ hq.ne']
  let L := g ⁻¹' K
  have hLC : IsClosed L := hK.preimage hgC
  have hpre : f ⁻¹' L = K := by ext z; simp [L,hgf]
  have hsub : L ⊆ K := by
    intro z hz
    have hy : g z ∈ K := hz
    have hcomb := hcv hx hy ht.le hq.le (show t+q=1 by dsimp [q]; ring)
    change f (g z) ∈ K at hcomb
    rwa [hfg] at hcomb
  have hnorm := normalizedVolume_map_affinity L hLC.measurableSet (t • x) q hq
  change (normalizedVolume (f ⁻¹' L)).map f = normalizedVolume L at hnorm
  rw [hpre] at hnorm
  have hmass := volume_affinity_preimage L hLC.measurableSet (t • x) q hq
  change (volume : Measure E) (f ⁻¹' L) =
    ENNReal.ofReal ((q^Module.finrank ℝ E)⁻¹) * (volume : Measure E) L at hmass
  rw [hpre] at hmass
  have hLfin : (volume : Measure E) L ≠ ∞ := ne_of_lt ((measure_mono hsub).trans_lt hfin.lt_top)
  have hLvol : (volume : Measure E) L ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hmass; exact hvol hmass
  have hratio : (volume : Measure E).real L = q^Module.finrank ℝ E * (volume : Measure E).real K := by
    have h := congrArg ENNReal.toReal hmass
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hq.le _))] at h
    change (volume : Measure E).real K = _ at h
    rw [h,mul_inv_cancel_left₀ (pow_pos hq _).ne']
    rfl
  let ν := normalizedVolume L
  let _ : IsProbabilityMeasure ν := normalizedVolume_probability L hLvol hLfin
  have hiK := normalizedVolume_integrable_id K hK.measurableSet hb
  have hiL := normalizedVolume_integrable_id L hLC.measurableSet (hb.subset hsub)
  have hcenter : (∫ z : E, z-a ∂ν) = t • (x-a) := by
    have he : (∫ z : E, z ∂ν) = t • x + q • a := by
      change (∫ z : E, z ∂normalizedVolume L) = _
      rw [← hnorm]
      change (∫ z : E, id z ∂((normalizedVolume K).map f)) = _
      rw [integral_map hfC.measurable.aemeasurable continuous_id.stronglyMeasurable.aestronglyMeasurable]
      change (∫ z : E, t • x + q • z ∂μ) = _
      have hqI : Integrable (fun z : E => q • z) μ := Integrable.smul q hiK
      rw [integral_add (integrable_const (t • x)) hqI,integral_const,probReal_univ,one_smul]
      exact congrArg (fun z : E => t • x + z) (integral_smul q (fun z : E => z))
    rw [integral_sub hiL (integrable_const _),integral_const,probReal_univ,one_smul,he]
    dsimp [q]
    rw [sub_smul,one_smul,smul_sub]
    abel
  have hfinite (T : Set E) (hT : MeasurableSet T) (hTb : Bornology.IsBounded T)
      [IsFiniteMeasure (normalizedVolume T)] :
      Integrable (fun z : E => ‖z-a‖^2) (normalizedVolume T) := by
    obtain ⟨R,hR⟩ := hTb.subset_closedBall a
    apply Integrable.of_bound (by fun_prop) (R^2)
    filter_upwards [normalizedVolume_ae_mem T hT] with z hz
    have hh : ‖z-a‖≤R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hR hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hi2K := hfinite K hK.measurableSet hb
  have hi2L := hfinite L hLC.measurableSet (hb.subset hsub)
  have hj : t^2 * ‖x-a‖^2 ≤ ∫ z : E, ‖z-a‖^2 ∂ν := by
    have hc : ConvexOn ℝ (Set.univ : Set E) (fun z : E => ‖z‖^2) :=
      (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set E))).pow (fun _ _ => norm_nonneg _) 2
    have he := hc.map_integral_le (by fun_prop) isClosed_univ
      (Filter.Eventually.of_forall (fun z : E => Set.mem_univ (z-a)))
      (hiL.sub (integrable_const a)) hi2L
    rw [hcenter,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at he
    exact he
  have hmeasure : ENNReal.ofReal (q^Module.finrank ℝ E) • ν ≤ μ := by
    dsimp [ν,μ]; rw [normalizedVolume,normalizedVolume,smul_smul]
    have hv : ENNReal.ofReal (q^Module.finrank ℝ E) * (volume : Measure E) K =
        (volume : Measure E) L := by
      apply (ENNReal.toReal_eq_toReal_iff' _ _).mp
      · rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hq.le _)]; exact hratio.symm
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
      · exact hLfin
    rw [← hv,ENNReal.mul_inv (Or.inr hfin) (Or.inr hvol),show ENNReal.ofReal (q^Module.finrank ℝ E) * ((ENNReal.ofReal (q^Module.finrank ℝ E))⁻¹ * ((volume : Measure E) K)⁻¹) = ((volume : Measure E) K)⁻¹ by
        rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos hq _)).ne' ENNReal.ofReal_ne_top, one_mul]]
    exact smul_le_smul_left _ (Measure.restrict_mono hsub le_rfl)
  have hmon := integral_mono_measure hmeasure (Filter.Eventually.of_forall (fun z : E => sq_nonneg ‖z-a‖)) hi2K
  rw [integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hq.le _),smul_eq_mul] at hmon
  calc
    _ ≤ (q^Module.finrank ℝ E)*(∫ z : E, ‖z-a‖^2 ∂ν) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hj (pow_nonneg hq.le _)
    _ ≤ _ := hmon

#print axioms convex_centroid_radius_moment
end ConvexDistancePolar
