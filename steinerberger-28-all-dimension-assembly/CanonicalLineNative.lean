/- SPDX-License-Identifier: MIT -/
import CanonicalBallTransfer
import Steinerberger28LineExtended
set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric ProbabilityTheory
open scoped ENNReal
namespace ShellCanonicalIso
open DistanceVarianceGini

theorem line_halfOpen_eq_closedBall_ae (b l : ℝ) :
    Ioc b (b+l) =ᵐ[(volume : Measure ℝ)] closedBall (b+l/2) (l/2) := by
  rw [Real.closedBall_eq_Icc,
    show b+l/2-l/2=b by ring,show b+l/2+l/2=b+l by ring]
  exact ae_eq_of_subset_of_measure_ge (fun _ hx=>⟨hx.1.le,hx.2⟩)
    (by rw [Real.volume_Ioc,Real.volume_Icc])
    measurableSet_Ioc.nullMeasurableSet (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

theorem fixedUniform_eq_uniformLine (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set ℝ) : fixedUniform v S=uniformLine v.toReal S := by
  unfold fixedUniform uniformLine
  rw [Measure.restrict_smul,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hv hvt),
    ENNReal.ofReal_toReal hvt]

/-- Actual one-dimensional Borel variance problem, using the exact
existing sharp interval theorem, now in the common centered closed-ball
classification interface. -/
theorem canonicalBallAt_line (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalBallAt (E:=ℝ) v := by
  let l:=v.toReal
  have hl:0<l:=ENNReal.toReal_pos hv hvt
  have hV : (volume : Measure ℝ) (closedBall 0 (l/2))=v := by
    rw [Real.volume_closedBall,show 2*(l/2)=l by ring]
    exact ENNReal.ofReal_toReal hvt
  apply canonicalBallAt_of_sharp_iff v hv hvt (l/2) (by positivity) (ENNReal.ofReal (l^2/18)) hV
  intro S hS hSv
  have hh := line_uniform_extendedVariance_sharp_iff hl hS
    (show (volume : Measure ℝ) S=ENNReal.ofReal l by rw [hSv]; exact (ENNReal.ofReal_toReal hvt).symm)
  dsimp only at hh
  rw [fixedUniform_eq_uniformLine v hv hvt S]
  unfold pairExtendedVariance
  simp only [Real.norm_eq_abs]
  change ENNReal.ofReal (l^2/18)≤evariance lineDistance ((uniformLine l S).prod (uniformLine l S)) ∧
    (evariance lineDistance ((uniformLine l S).prod (uniformLine l S))=ENNReal.ofReal (l^2/18) ↔ _)
  refine ⟨hh.1,?_⟩
  constructor
  · intro h
    obtain ⟨b,hb⟩ := hh.2.mp h
    exact ⟨b+l/2,hb.trans (line_halfOpen_eq_closedBall_ae b l)⟩
  · rintro ⟨z,hz⟩
    apply hh.2.mpr
    refine ⟨z-l/2,hz.trans ?_⟩
    have h := (line_halfOpen_eq_closedBall_ae (z-l/2) l).symm
    rwa [show z-l/2+l/2=z by ring] at h

#print axioms canonicalBallAt_line
end ShellCanonicalIso
