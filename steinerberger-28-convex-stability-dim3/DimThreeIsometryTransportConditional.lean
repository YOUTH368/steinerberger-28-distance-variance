/- SPDX-License-Identifier: MIT -/
import DimThreeAxialPotential
import IsometryTransportCore
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Concrete three-dimensional model statement, used only as a hypothesis in
the transport wrapper. -/
def ConcreteThreeVarianceGap : Prop :=
  ∀ (S : Set VarianceDThree.Space), Convex ℝ S →
    (volume : Measure VarianceDThree.Space) S ≠ 0 →
    (volume : Measure VarianceDThree.Space) S ≠ ∞ →
    let a := ∫ x : VarianceDThree.Space, x ∂normalizedVolume S
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure VarianceDThree.Space).real (B \ S) /
        (volume : Measure VarianceDThree.Space).real B
      (volume : Measure VarianceDThree.Space) B = (volume : Measure VarianceDThree.Space) S ∧
        (2 * ((Module.finrank ℝ VarianceDThree.Space : ℝ) + 2) /
          (Module.finrank ℝ VarianceDThree.Space : ℝ) ^ 2) *
          pairDistanceVariance (normalizedVolume B) * δ ^ 2 ≤
          pairDistanceVariance (normalizedVolume S) - pairDistanceVariance (normalizedVolume B)

/-- Transport the quantitative model result to arbitrary three-dimensional
real inner-product spaces. The measurable case is lifted first. -/
theorem measurable_finrank_three_variance_quadratic_deficit_of_model
    (hModel : ConcreteThreeVarianceGap) (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hK : MeasurableSet K) (hcv : Convex ℝ K)
    (h0 : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (10/9:ℝ) * pairDistanceVariance (normalizedVolume B) * δ^2 ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let M := VarianceDThree.Space
  let L : E ≃ₗᵢ[ℝ] M := modelIsometry (hd.trans VarianceDThree.finrank_space.symm)
  let S : Set M := L.symm ⁻¹' K
  have hS : MeasurableSet S := L.symm.continuous.measurable hK
  have hsc : Convex ℝ S := hcv.linear_preimage L.symm.toLinearEquiv.toLinearMap
  have hpre : L ⁻¹' S = K := by ext x; simp [S]
  have hVS : (volume : Measure M) S = (volume : Measure E) K :=
    volume_isometry_preimage L.symm K hK
  have hkMap : (normalizedVolume K).map L = normalizedVolume S := by
    rw [← hpre]
    exact normalizedVolume_map_isometry L S hS
  let a := ∫ x : E, x ∂normalizedVolume K
  let aS := ∫ x : M, x ∂normalizedVolume S
  have ha : aS = L a := by
    change (∫ x : M, x ∂normalizedVolume S) = L a
    rw [← hkMap]
    calc
      _ = ∫ x : E, L x ∂normalizedVolume K :=
        integral_map L.continuous.measurable.aemeasurable
          continuous_id.stronglyMeasurable.aestronglyMeasurable
      _ = L a := L.toLinearIsometry.integral_comp_comm id
  obtain ⟨r,hr,hVol,hGap⟩ := hModel
    S hsc (hVS.trans_ne h0) (hVS.trans_ne hfin)
  let BM := closedBall aS r
  let B := closedBall a r
  have hpreB : L ⁻¹' BM = B := by
    change L ⁻¹' closedBall aS r = closedBall a r
    rw [isometry_preimage_closedBall, ha, L.symm_apply_apply]
  have hvBall : (volume : Measure M) BM = (volume : Measure E) B := by
    rw [← volume_isometry_preimage L BM isClosed_closedBall.measurableSet, hpreB]
  have hBvol : (volume : Measure E) B = (volume : Measure E) K :=
    hvBall.symm.trans (hVol.trans hVS)
  have hBmap : (normalizedVolume B).map L = normalizedVolume BM := by
    rw [← hpreB]
    exact normalizedVolume_map_isometry L BM isClosed_closedBall.measurableSet
  let _ : IsProbabilityMeasure (normalizedVolume K) := normalizedVolume_probability K h0 hfin
  let _ : IsProbabilityMeasure (normalizedVolume B) := normalizedVolume_probability B
    (hBvol.trans_ne h0) (hBvol.trans_ne hfin)
  have hvK : pairDistanceVariance (normalizedVolume S) =
      pairDistanceVariance (normalizedVolume K) := by
    rw [← hkMap]
    exact pairDistanceVariance_map_isometry _ L
  have hvB : pairDistanceVariance (normalizedVolume BM) =
      pairDistanceVariance (normalizedVolume B) := by
    rw [← hBmap]
    exact pairDistanceVariance_map_isometry _ L
  have hpreD : L ⁻¹' (BM \ S) = B \ K := by
    rw [preimage_sdiff,hpreB,hpre]
  have hVD : (volume : Measure M) (BM \ S) = (volume : Measure E) (B \ K) := by
    rw [← volume_isometry_preimage L (BM \ S) (isClosed_closedBall.measurableSet.diff hS), hpreD]
  let δM := (volume : Measure M).real (BM \ S) / (volume : Measure M).real BM
  let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
  have hδ : δM = δ := by
    change ((volume : Measure M) (BM \ S)).toReal / ((volume : Measure M) BM).toReal =
      ((volume : Measure E) (B \ K)).toReal / ((volume : Measure E) B).toReal
    rw [hVD,hvBall]
  change (2*((Module.finrank ℝ M : ℝ)+2)/(Module.finrank ℝ M : ℝ)^2)*
      pairDistanceVariance (normalizedVolume BM)*δM^2 ≤
      pairDistanceVariance (normalizedVolume S) -
      pairDistanceVariance (normalizedVolume BM) at hGap
  rw [hvK,hvB,hδ] at hGap
  refine ⟨r,hr,hBvol,?_⟩
  norm_num [M, VarianceDThree.finrank_space] at hGap
  exact hGap

/-- The concrete model comparison transfers to arbitrary real dimension
three, with actual Haar volume and pair-distance variance. -/
theorem actual_finrank_three_variance_quadratic_deficit_of_model
    (hModel : ConcreteThreeVarianceGap) (hd : Module.finrank ℝ E = 3)
    (K : Set E) (hcv : Convex ℝ K)
    (h0 : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (10/9:ℝ) * pairDistanceVariance (normalizedVolume B) * δ^2 ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  have hae : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hcv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hdiff (S : Set E) : (volume : Measure E).real (S \ closure K) =
      (volume : Measure E).real (S \ K) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    exact congrArg (fun p : Prop => x ∈ S ∧ ¬p) hx
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hcv
  obtain ⟨r,hr,hBall,hGap⟩ := measurable_finrank_three_variance_quadratic_deficit_of_model
    hModel hd (closure K) isClosed_closure.measurableSet hcv.closure (hV.trans_ne h0) (hV.trans_ne hfin)
  rw [hmap,hV] at hBall
  rw [hmap,hdiff] at hGap
  exact ⟨r,hr,hBall,hGap⟩

#print axioms actual_finrank_three_variance_quadratic_deficit_of_model

end ConvexDistancePolar
