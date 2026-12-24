/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

set_option warningAsError true

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ConvexDistancePolar

/-- Sliding a symmetric interval away from zero decreases the integral of an
even, continuous function that is decreasing on the positive ray. This is
the one-dimensional slicing ingredient for disk-average Laplacian monotonicity. -/
theorem even_sliding_interval_integral_antitone
    (h : ℝ → ℝ) (hc : Continuous h) (he : Function.Even h)
    (hm : AntitoneOn h (Ici 0)) {A : ℝ} (hA : 0 ≤ A) :
    AntitoneOn (fun r => ∫ t in (r-A)..(r+A), h t) (Ici 0) := by
  let H (r : ℝ) := ∫ t in (0:ℝ)..r, h t
  let G (r : ℝ) := H (r+A) - H (r-A)
  have hH (r : ℝ) : HasDerivAt H (h r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hG (r : ℝ) : HasDerivAt G (h (r+A)-h (r-A)) r := by
    have hp := (hH (r+A)).comp r ((hasDerivAt_id r).add_const A)
    have hq := (hH (r-A)).comp r ((hasDerivAt_id r).sub_const A)
    simpa only [G, Function.comp_def, id_eq, mul_one] using hp.fun_sub hq
  have hEq (r : ℝ) : G r = ∫ t in (r-A)..(r+A), h t := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable 0 (r-A))
      (hc.intervalIntegrable (r-A) (r+A))
    dsimp only [G,H]
    linarith
  have hAnt : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro x _
      exact (hG x).continuousAt.continuousWithinAt
    · intro x _
      exact (hG x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hG x).deriv]
      apply sub_nonpos.mpr
      have hAbs : h |x-A| = h (x-A) := by
        by_cases hz : 0 ≤ x-A
        · rw [abs_of_nonneg hz]
        · rw [abs_of_neg (lt_of_not_ge hz), he (x-A)]
      have hle : |x-A| ≤ x+A := abs_le.mpr ⟨by linarith,by linarith⟩
      exact (hm (show |x-A| ∈ Ici 0 from mem_Ici.mpr (abs_nonneg (x-A))) (show x+A ∈ Ici 0 from mem_Ici.mpr (add_nonneg hx0 hA)) hle).trans_eq hAbs
  intro x hx y hy hxy
  change (∫ t in (y-A)..(y+A), h t) ≤ ∫ t in (x-A)..(x+A), h t
  rw [← hEq x, ← hEq y]
  exact hAnt hx hy hxy

#print axioms even_sliding_interval_integral_antitone

end ConvexDistancePolar
