/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Same physical variance convention as CanonicalShellAt, for the
solid-ball regime including dimension one modulo null endpoints. -/
def CanonicalBallAt (v : ℝ≥0∞) : Prop :=
  ∃ r : ℝ, 0 < r ∧ fixedCompetitor v (closedBall (0:E) r) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      pairExtendedVariance (fixedUniform v (closedBall (0:E) r)) ≤
        pairExtendedVariance (fixedUniform v S)) ∧
    (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      ((∀ T : Set E, MeasurableSet T → (volume : Measure E) T = v →
        pairExtendedVariance (fixedUniform v S) ≤ pairExtendedVariance (fixedUniform v T)) ↔
      ∃ z : E, S =ᵐ[(volume : Measure E)] closedBall z r))

omit [Nontrivial E] in
theorem closedBall_fixedCompetitor (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (r : ℝ) (hV : (volume : Measure E) (closedBall (0:E) r) = v) :
    fixedCompetitor v (closedBall (0:E) r) := by
  let B := closedBall (0:E) r
  let μ := fixedUniform v B
  let _ : IsProbabilityMeasure μ := fixedUniform_probability v hv hvt B hV
  have hae : ∀ᵐ x ∂μ, x ∈ B := by
    unfold μ fixedUniform B
    exact ae_restrict_mem measurableSet_closedBall
  refine ⟨measurableSet_closedBall,hV,?_⟩
  change Integrable (fun p : E × E => ‖p.1-p.2‖^2) (μ.prod μ)
  apply (integrable_const ((2*r)^2 : ℝ)).mono' (by fun_prop)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae,
    measurePreserving_snd.quasiMeasurePreserving.ae hae] with p hp hq
  have hB : ‖p.1-p.2‖ ≤ 2*r := by
    have h := dist_triangle p.1 (0:E) p.2
    rw [dist_comm (0:E) p.2] at h
    rw [← dist_eq_norm]
    exact h.trans (by linarith [mem_closedBall.mp hp,mem_closedBall.mp hq])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

theorem openBall_ae_eq_closedBall (z : E) (r : ℝ) :
    ball z r =ᵐ[(volume : Measure E)] closedBall z r := by
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    ((Measure.addHaar_closedBall_eq_addHaar_ball volume z r).le)
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne

omit [Nontrivial E] in
/-- Generic extraction of actual Borel attainment and optimizer
classification from the exact sharp lower bound/equality cases on the
native low-dimensional model. The constant C is arbitrary. -/
theorem canonicalBallAt_of_sharp_iff (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (r : ℝ) (hr : 0 < r) (C : ℝ≥0∞)
    (hV : (volume : Measure E) (closedBall (0:E) r) = v)
    (hSharp : ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      C ≤ pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S) = C ↔
        ∃ z : E, S =ᵐ[(volume : Measure E)] closedBall z r)) :
    CanonicalBallAt (E:=E) v := by
  have hB := closedBall_fixedCompetitor v hv hvt r hV
  have hEq : pairExtendedVariance (fixedUniform v (closedBall (0:E) r))=C :=
    (hSharp _ hB.1 hV).2.mpr ⟨0,Filter.EventuallyEq.rfl⟩
  refine ⟨r,hr,hB,?_,?_⟩
  · intro S hS hvol
    rw [hEq]
    exact (hSharp S hS hvol).1
  · intro S hS hvol
    constructor
    · intro hmin
      have h := hmin _ hB.1 hV
      rw [hEq] at h
      exact (hSharp S hS hvol).2.mp (le_antisymm h (hSharp S hS hvol).1)
    · intro hs T hT hTV
      rw [(hSharp S hS hvol).2.mpr hs]
      exact (hSharp T hT hTV).1

/-- Companion extraction when a native exact proof uses open balls. -/
theorem canonicalBallAt_of_open_sharp_iff (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (r : ℝ) (hr : 0 < r) (C : ℝ≥0∞)
    (hV : (volume : Measure E) (ball (0:E) r) = v)
    (hSharp : ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      C ≤ pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S) = C ↔
        ∃ z : E, S =ᵐ[(volume : Measure E)] ball z r)) :
    CanonicalBallAt (E:=E) v := by
  apply canonicalBallAt_of_sharp_iff v hv hvt r hr C
    ((Measure.addHaar_closedBall_eq_addHaar_ball volume (0:E) r).trans hV)
  intro S hS hvol
  refine ⟨(hSharp S hS hvol).1,?_⟩
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (hSharp S hS hvol).2.mp h
    exact ⟨z,hz.trans (openBall_ae_eq_closedBall z r)⟩
  · rintro ⟨z,hz⟩
    exact (hSharp S hS hvol).2.mpr ⟨z,hz.trans (openBall_ae_eq_closedBall z r).symm⟩

#print axioms closedBall_fixedCompetitor
#print axioms openBall_ae_eq_closedBall
#print axioms canonicalBallAt_of_sharp_iff
#print axioms canonicalBallAt_of_open_sharp_iff
end ShellCanonicalIso
