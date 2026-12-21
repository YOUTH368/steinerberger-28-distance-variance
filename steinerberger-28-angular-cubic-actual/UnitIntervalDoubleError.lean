/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

set_option warningAsError true
open Set MeasureTheory

namespace VarianceRadialError

theorem double_integral_error {u K : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ Icc u (u+1), IntervalIntegrable (f s) volume u (u+1))
    (hg : ∀ s ∈ Icc u (u+1), IntervalIntegrable (g s) volume u (u+1))
    (hf₁ : IntervalIntegrable (fun s => ∫ t in u..u+1, f s t) volume u (u+1))
    (hg₁ : IntervalIntegrable (fun s => ∫ t in u..u+1, g s t) volume u (u+1))
    (hb : ∀ s ∈ Icc u (u+1), ∀ t ∈ Icc u (u+1), 0 ≤ g s t - f s t ∧ g s t - f s t ≤ K) :
    let F := ∫ s in u..u+1, ∫ t in u..u+1, f s t
    let G := ∫ s in u..u+1, ∫ t in u..u+1, g s t
    0 ≤ G-F ∧ G-F ≤ K := by
  have hle : u ≤ u+1 := by linarith
  have hconst (c : ℝ) : (∫ _ in u..u+1, c) = c := by
    rw [intervalIntegral.integral_const]
    simp
  have hin (s : ℝ) (hs : s ∈ Icc u (u+1)) :
      0 ≤ (∫ t in u..u+1, g s t)-(∫ t in u..u+1, f s t) ∧
        (∫ t in u..u+1, g s t)-(∫ t in u..u+1, f s t) ≤ K := by
    rw [← intervalIntegral.integral_sub (hg s hs) (hf s hs)]
    have hi := (hg s hs).sub (hf s hs)
    constructor
    · rw [← hconst 0]
      exact intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
        (fun t ht => (hb s hs t ht).1)
    · rw [← hconst K]
      exact intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
        (fun t ht => (hb s hs t ht).2)
  dsimp only
  rw [← intervalIntegral.integral_sub hg₁ hf₁]
  have hi := hg₁.sub hf₁
  constructor
  · rw [← hconst 0]
    exact intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
      (fun s hs => (hin s hs).1)
  · rw [← hconst K]
    exact intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
      (fun s hs => (hin s hs).2)

#print axioms double_integral_error
end VarianceRadialError
