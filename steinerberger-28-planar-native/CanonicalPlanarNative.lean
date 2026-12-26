/- SPDX-License-Identifier: MIT -/
import PlanarNativeSlice09
import CanonicalBallIsometry
import CanonicalModelDispatch
import CanonicalShapeMaster

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal

namespace ShellCanonicalIso

/-- The native planar probability law is the common fixed-volume law at the
actual prescribed measure of the region. -/
theorem fixedUniform_eq_planarNative (v : ℝ≥0∞) (S : Set ℂ)
    (hV : (volume : Measure ℂ) S = v) :
    fixedUniform v S = NativeLow.VarianceCut.planarUniformOn S := by
  unfold fixedUniform NativeLow.VarianceCut.planarUniformOn
  rw [Measure.restrict_smul,hV]

/-- The existing exact native planar endpoint gives the actual canonical
ball statement at every positive finite prescribed volume. -/
theorem canonicalBallAt_planar (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=ℂ) v := by
  let r := Real.sqrt (v.toReal/Real.pi)
  have hq : 0 < v.toReal/Real.pi := div_pos (ENNReal.toReal_pos hv hvt) Real.pi_pos
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hV : (volume : Measure ℂ) (closedBall (0:ℂ) r) = v := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
    have hr2 : r^2 = v.toReal/Real.pi := Real.sq_sqrt hq.le
    rw [hr2,show Real.pi*(v.toReal/Real.pi)=v.toReal by field_simp [Real.pi_ne_zero],
      ENNReal.ofReal_toReal hvt]
  apply canonicalBallAt_of_sharp_iff v hv hvt r hr
    (ENNReal.ofReal (NativeLow.DiskMeanProof.planarC2 * v.toReal)) hV
  intro S hS hSv
  have hS0 : (volume : Measure ℂ) S ≠ 0 := by simpa only [hSv] using hv
  have hST : (volume : Measure ℂ) S ≠ ∞ := by simpa only [hSv] using hvt
  have hh := NativeLow.DiskMeanProof.planar_area_evariance_sharp_iff S hS hS0 hST
  dsimp only at hh
  rw [Measure.real, hSv] at hh
  rw [fixedUniform_eq_planarNative v S hSv]
  unfold pairExtendedVariance
  refine ⟨hh.1,?_⟩
  constructor
  · intro heq
    exact hh.2.mp heq.symm
  · intro ht
    exact (hh.2.mpr ht).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An unconditional canonical optimizer classification for any real
finite-dimensional inner-product ambient space of dimension two. -/
theorem canonicalBallAt_dim_two (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 2) : CanonicalBallAt (E:=E) v := by
  have heq : Module.finrank ℝ ℂ = Module.finrank ℝ E := by simp [hd]
  exact canonicalBallAt_of_isometry (sameFinrankIsometry heq) v hv hvt
    (canonicalBallAt_planar v hv hvt)

/-- The common all-region canonical optimizer assertion itself, without
any unproved native-case premise in dimension two. -/
theorem canonicalShapeAt_dim_two (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : Module.finrank ℝ E = 2) : CanonicalShapeAt (E:=E) v := by
  apply canonicalShapeAt_of_dimension_cases v hv hvt
  · intro _
    exact canonicalBallAt_dim_two v hv hvt hd
  · intro h
    omega

#print axioms fixedUniform_eq_planarNative
#print axioms canonicalBallAt_planar
#print axioms canonicalBallAt_dim_two
#print axioms canonicalShapeAt_dim_two
end ShellCanonicalIso
