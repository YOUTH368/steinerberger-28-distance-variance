/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
namespace VarianceMixtureScalar

/-- A scalar Jensen inequality for the squared radial factor of a
probability mixture. -/
theorem Jensen_smul_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (P : ℝ → ℝ) (hP : Continuous P) (hC : ConcaveOn ℝ (Ici 0) P)
    (a : ℝ) (ha : 0 ≤ a) (hs : ∀ᵐ s ∂ν, 0 ≤ s)
    (hS : Integrable (fun s : ℝ => s) ν)
    (hI : Integrable (fun s : ℝ => P (s*a)) ν) :
    (∫ s, P (s*a) ∂ν) ≤ P ((∫ s, s ∂ν)*a) := by
  have hf : Integrable (fun s : ℝ => s*a) ν := hS.mul_const a
  have hmem : ∀ᵐ s : ℝ ∂ν, s*a ∈ Ici (0:ℝ) :=
    hs.mono fun s h => mul_nonneg h ha
  have hgc : Integrable (P ∘ (fun s : ℝ => s*a)) ν := hI
  have hj := hC.le_map_integral hP.continuousOn isClosed_Ici hmem hf hgc
  change (∫ s, P (s*a) ∂ν) ≤ P (∫ s,s*a ∂ν) at hj
  rw [integral_mul_const] at hj
  exact hj

/-- At fixed second moment, a nonnegative mean-distance comparison yields
the variance comparison; a strict mean comparison gives strictness. -/
theorem variance_comparison {mA mB cross Q : ℝ}
    (hA : 0 ≤ mA) (hD : mA-mB ≤ 2*(cross-mB))
    (hC : cross ≤ mB) :
    2*Q-mB^2 ≤ 2*Q-mA^2 := by
  have hm : mA ≤ mB := by linarith
  nlinarith only [pow_le_pow_left₀ hA hm 2]

theorem variance_comparison_strict {mA mB cross Q : ℝ}
    (hA : 0 ≤ mA) (hD : mA-mB < 2*(cross-mB))
    (hC : cross ≤ mB) :
    2*Q-mB^2 < 2*Q-mA^2 := by
  have hm : mA < mB := by linarith
  have hpow := pow_lt_pow_left₀ hm hA (show (2:ℕ) ≠ 0 by decide)
  linarith only [hpow]

#print axioms Jensen_smul_nonneg
#print axioms variance_comparison
#print axioms variance_comparison_strict
end VarianceMixtureScalar
