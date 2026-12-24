/- SPDX-License-Identifier: MIT -/
import OutwardAmbientTransport
import SymmetricConeMoments
import ConvexHausdorffAbsolute
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace Pointwise
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Product witness transported back into the actual ambient Hilbert space.
Preserves Haar mismatch mass and its weighted moment, and its actual
Hausdorff distance equals the parameter height. -/
theorem ambient_reverse_symmetric_witness (e:E) (he:‖e‖=1)
    {c:ℝ} (hc:0<c) (hc2:2<c^2) (hc4:c^2≤4) :
    let L := (ℝ ∙ e : Submodule ℝ E)
    let B := closedBall (0:E) 1
    let μ := (volume : Measure ℝ).prod (volume : Measure Lᗮ)
    ∃ K : ℝ→Set E, ∀ᶠ h:ℝ in 𝓝[>] 0,
      let P := symmetricConeWitness (E:=Lᗮ) c h
      IsCompact (K h) ∧ Convex ℝ (K h) ∧ (∀ x∈K h,-x∈K h) ∧
      closedBall (0:E) (1-h)⊆K h ∧ K h⊆closedBall (0:E) (1+h) ∧
      hausdorffDist (K h) B=h ∧
      (volume : Measure E) ((K h\B)∪(B\K h))=μ ((P\ballSquared 1)∪(ballSquared 1\P)) ∧
      (∫ x:E in (K h\B)∪(B\K h), |‖x‖^2-1|) =
        ∫ x : ℝ×Lᗮ in (P\ballSquared 1)∪(ballSquared 1\P),
          |x.1^2+‖x.2‖^2-1| ∂μ := by
  dsimp only
  let L := (ℝ ∙ e : Submodule ℝ E)
  let B := closedBall (0:E) 1
  let μ := (volume : Measure ℝ).prod (volume : Measure Lᗮ)
  obtain ⟨F,hF,hFe,hFN⟩ := ambient_axis_linear_coordinates e he
  let K (h:ℝ) := F ⁻¹' symmetricConeWitness (E:=Lᗮ) c h
  have hpreBall (r:ℝ) (hr:0≤r) : F ⁻¹' ballSquared r=closedBall (0:E) r := by
    ext x
    change (F x).1^2+‖(F x).2‖^2≤r^2 ↔ _
    rw [hFN,mem_closedBall,dist_zero_right]
    exact sq_le_sq₀ (norm_nonneg _) hr
  refine ⟨K,?_⟩
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hs : ∀ᶠ h:ℝ in 𝓝[>] 0,h<1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs,eventually_symmetricConeWitness_geometry (E:=Lᗮ) hc hc2 hc4] with h hh hh1 hw
  dsimp only at hw ⊢
  let P := symmetricConeWitness (E:=Lᗮ) c h
  have hcmp : IsCompact (K h) := by
    have heq : K h = F.symm '' P := by
      ext x
      constructor
      · intro hx; exact ⟨F x,hx,F.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩; change F (F.symm y)∈P; rwa [F.apply_symm_apply]
    rw [heq]
    exact hw.1.image F.symm.toLinearMap.continuous_of_finiteDimensional
  have hcv : Convex ℝ (K h) := hw.2.1.linear_preimage F.toLinearMap
  have hinner : closedBall (0:E) (1-h)⊆K h := by
    rw [←hpreBall _ (by linarith)]
    exact preimage_mono hw.2.2.2.1
  have houter : K h⊆closedBall (0:E) (1+h) := by
    rw [←hpreBall _ (by linarith)]
    exact preimage_mono hw.2.2.2.2.1
  have hapex : (1+h)•e ∈ K h := by
    change F ((1+h)•e)∈P
    rw [map_smul,hFe]
    simpa using hw.2.2.2.2.2
  have hHupper := ConvexDistancePolar.hausdorff_le_of_ball_sandwich (K h) 0 1 h
    zero_lt_one hh.le hh1.le hinner houter
  have hBne : B.Nonempty := ⟨0,by simp [B]⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_,hapex⟩ hBne
    hcmp.isBounded isBounded_closedBall
  have hHlower : h≤hausdorffDist (K h) B := by
    apply le_trans _ (Metric.infDist_le_hausdorffDist_of_mem hapex hfin)
    apply (Metric.le_infDist hBne).mpr
    intro x hx
    have hN : ‖x‖≤1 := by simpa only [B,mem_closedBall,dist_zero_right] using hx
    have ht := norm_sub_norm_le ((1+h)•e) x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+h),he,mul_one,←dist_eq_norm] at ht
    linarith
  let T := (P\ballSquared 1)∪(ballSquared 1\P)
  have hPB : MeasurableSet (ballSquared (E:=Lᗮ) 1) :=
    (compact_ballSquared 1 zero_le_one).isClosed.measurableSet
  have hT : MeasurableSet T := (hw.1.isClosed.measurableSet.diff hPB).union
    (hPB.diff hw.1.isClosed.measurableSet)
  have hpre : F ⁻¹' T=(K h\B)∪(B\K h) := by
    unfold T
    rw [preimage_union,preimage_sdiff,preimage_sdiff,hpreBall 1 zero_le_one]
  have hsym : ∀ x∈K h,-x∈K h := by
    intro x hx
    change F (-x)∈P
    rw [map_neg]
    exact hw.2.2.1 _ hx
  refine ⟨hcmp,hcv,hsym,hinner,houter,le_antisymm hHupper hHlower,?_,?_⟩
  · rw [←hpre]
    exact hF.measure_preimage hT.nullMeasurableSet
  · let f : ℝ×Lᗮ→ℝ := fun x=>|x.1^2+‖x.2‖^2-1|
    have hf : AEStronglyMeasurable f ((volume : Measure E).map F) := by
      apply Continuous.aestronglyMeasurable; unfold f; fun_prop
    have hm := setIntegral_map (μ:=(volume : Measure E)) hT hf hF.measurable.aemeasurable
    rw [hF.map_eq,hpre] at hm
    have hEq (x:E) : f (F x)=|‖x‖^2-1| := by unfold f; rw [hFN]
    simp_rw [hEq] at hm
    exact hm.symm
end OutwardTopGraph
#print axioms OutwardTopGraph.ambient_reverse_symmetric_witness
