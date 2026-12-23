/- SPDX-License-Identifier: MIT -/
import ConvexGeometryCore
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Equal real dimension gives an actual norm-preserving linear equivalence,
via orthonormal bases and reindexing their Euclidean coordinate spaces. -/
noncomputable def modelIsometry (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    E ≃ₗᵢ[ℝ] F :=
  (((stdOrthonormalBasis ℝ E).reindex (finCongr h)).repr).trans
    (stdOrthonormalBasis ℝ F).repr.symm

theorem volume_isometry_preimage (L : E ≃ₗᵢ[ℝ] F) (S : Set F) (hS : MeasurableSet S) :
    (volume : Measure E) (L ⁻¹' S) = (volume : Measure F) S := by
  rw [← Measure.map_apply L.continuous.measurable hS, L.measurePreserving.map_eq]

/-- Normalizing ambient volume commutes with a change of Euclidean model. -/
theorem normalizedVolume_map_isometry (L : E ≃ₗᵢ[ℝ] F) (S : Set F)
    (hS : MeasurableSet S) :
    (normalizedVolume (L ⁻¹' S)).map L = normalizedVolume S := by
  rw [normalizedVolume, normalizedVolume, Measure.map_smul,
    ← Measure.restrict_map L.continuous.measurable hS, L.measurePreserving.map_eq,
    volume_isometry_preimage L S hS]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem isometry_preimage_closedBall (L : E ≃ₗᵢ[ℝ] F) (a : F) (r : ℝ) :
    L ⁻¹' closedBall a r = closedBall (L.symm a) r := by
  ext x
  change dist (L x) a ≤ r ↔ dist x (L.symm a) ≤ r
  rw [← L.isometry.dist_eq x (L.symm a), L.apply_symm_apply]

/-- The actual pair-distance variance is unchanged by change of orthonormal model. -/
theorem pairDistanceVariance_map_isometry (μ : Measure E) [IsProbabilityMeasure μ]
    (L : E ≃ₗᵢ[ℝ] F) :
    pairDistanceVariance (μ.map L) = pairDistanceVariance μ := by
  have hf : Measurable L := L.continuous.measurable
  have hf₂ := (hf.prodMap hf).aemeasurable (μ := μ.prod μ)
  have hdist (p : E × E) : ‖L p.1 - L p.2‖ = ‖p.1 - p.2‖ := by
    rw [← map_sub, L.norm_map]
  unfold pairDistanceVariance
  rw [Measure.map_prod_map μ μ hf hf, integral_map hf₂ (by fun_prop),
    integral_map hf₂ (by fun_prop)]
  change (∫ p : E × E, ‖L p.1 - L p.2‖ ^ 2 ∂μ.prod μ) -
    (∫ p : E × E, ‖L p.1 - L p.2‖ ∂μ.prod μ) ^ 2 = _
  simp_rw [hdist]



#print axioms modelIsometry
#print axioms normalizedVolume_map_isometry
#print axioms pairDistanceVariance_map_isometry
end ConvexDistancePolar
