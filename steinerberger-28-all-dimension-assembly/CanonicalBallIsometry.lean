/- SPDX-License-Identifier: MIT -/
import CanonicalBallTransfer
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ShellCanonicalIso
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
  [Nontrivial E] [Nontrivial F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace E] [MeasurableSpace F]
  [BorelSpace E] [BorelSpace F] [Nontrivial E] [Nontrivial F] in
theorem closedBall_preimage_isometry (L : E ≃ₗᵢ[ℝ] F) (z : E) (r:ℝ) :
    L ⁻¹' closedBall (L z) r = closedBall z r := by
  ext x
  change dist (L x) (L z) ≤ r ↔ dist x z ≤ r
  rw [L.isometry.dist_eq]

omit [Nontrivial E] [Nontrivial F] in
/-- Isometric transport of all actual Borel low-dimensional optimizers,
with exactly the same radius and prescribed physical volume. -/
theorem canonicalBallAt_of_isometry (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=E) v → CanonicalBallAt (E:=F) v := by
  rintro ⟨r,hr,hB,hmin,hclass⟩
  let T₀ : Set F := closedBall (0:F) r
  have hTm : MeasurableSet T₀ := measurableSet_closedBall
  have hpre : L ⁻¹' T₀ = closedBall (0:E) r := by
    simpa only [T₀,L.map_zero] using closedBall_preimage_isometry L (0:E) r
  have hTv : (volume : Measure F) T₀ = v := by
    rw [← L.measurePreserving.measure_preimage hTm.nullMeasurableSet,hpre]
    exact hB.2.1
  have hT₀ : fixedCompetitor v T₀ := closedBall_fixedCompetitor v hv hvt r hTv
  have hTval : pairExtendedVariance (fixedUniform v T₀) =
      pairExtendedVariance (fixedUniform v (closedBall (0:E) r)) := by
    rw [fixedValue_preimage L v hv hvt T₀ hTm hTv,hpre]
  refine ⟨r,hr,hT₀,?_,?_⟩
  · intro S hSm hSv
    have hP := L.measurePreserving.measure_preimage hSm.nullMeasurableSet
    rw [hSv] at hP
    rw [show closedBall (0:F) r=T₀ from rfl,hTval,
      fixedValue_preimage L v hv hvt S hSm hSv]
    exact hmin _ (hSm.preimage L.continuous.measurable) hP
  · intro S hSm hSv
    let P : Set E := L ⁻¹' S
    have hPm : MeasurableSet P := hSm.preimage L.continuous.measurable
    have hPv : (volume : Measure E) P = v := by
      unfold P
      rw [L.measurePreserving.measure_preimage hSm.nullMeasurableSet,hSv]
    have hPS : pairExtendedVariance (fixedUniform v S) =
        pairExtendedVariance (fixedUniform v P) := fixedValue_preimage L v hv hvt S hSm hSv
    constructor
    · intro hopt
      have hPopt : ∀ U : Set E, MeasurableSet U → (volume : Measure E) U = v →
          pairExtendedVariance (fixedUniform v P) ≤ pairExtendedVariance (fixedUniform v U) := by
        intro U hUm hUv
        have hV := L.symm.measurePreserving.measure_preimage hUm.nullMeasurableSet
        rw [hUv] at hV
        rw [← hPS,fixedValue_preimage L.symm v hv hvt U hUm hUv]
        exact hopt _ (hUm.preimage L.symm.continuous.measurable) hV
      obtain ⟨z,hz⟩ := (hclass P hPm hPv).mp hPopt
      refine ⟨L z,?_⟩
      have hh := L.symm.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hz
      filter_upwards [hh] with y hy
      change (L (L.symm y) ∈ S) = (L.symm y ∈ closedBall z r) at hy
      change (y ∈ S) = (y ∈ closedBall (L z) r)
      rw [←closedBall_preimage_isometry L z r] at hy
      simpa only [Set.mem_preimage,L.apply_symm_apply] using hy
    · rintro ⟨z,hz⟩ T hTm' hTv'
      have hPball : P =ᵐ[(volume : Measure E)] closedBall (L.symm z) r := by
        have hh := L.measurePreserving.quasiMeasurePreserving.tendsto_ae.eventually hz
        filter_upwards [hh] with x hx
        change (L x ∈ S) = (L x ∈ closedBall z r) at hx
        change (L x ∈ S) = (x ∈ closedBall (L.symm z) r)
        rw [← closedBall_preimage_isometry L (L.symm z) r,L.apply_symm_apply]
        exact hx
      have hTpreV := L.measurePreserving.measure_preimage hTm'.nullMeasurableSet
      rw [hTv'] at hTpreV
      rw [hPS,fixedValue_preimage L v hv hvt T hTm' hTv']
      exact (hclass P hPm hPv).mpr ⟨L.symm z,hPball⟩ _
        (hTm'.preimage L.continuous.measurable) hTpreV

omit [Nontrivial E] [Nontrivial F] in
theorem canonicalBallAt_iff_isometry (L : E ≃ₗᵢ[ℝ] F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=E) v ↔ CanonicalBallAt (E:=F) v :=
  ⟨canonicalBallAt_of_isometry L v hv hvt,canonicalBallAt_of_isometry L.symm v hv hvt⟩

#print axioms canonicalBallAt_of_isometry
#print axioms canonicalBallAt_iff_isometry
end ShellCanonicalIso
