/- SPDX-License-Identifier: MIT -/
import Mathlib.Algebra.Ring.Parity
import Lean.Elab.Tactic.Omega

set_option warningAsError true
namespace ShellCanonicalIso
/-- The exact natural-number partition needed for the unified Euclidean
optimizer theorem. This is arithmetic only, not a shape theorem. -/
theorem positive_dimension_partition (d : ℕ) (hd : 0 < d) :
    (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) ∨
      (6 ≤ d ∧ d ≤ 8 ∧ Even d) ∨
      (∃ k : ℕ, 2 ≤ k ∧ k ≤ 15 ∧ d = 2*k+1) ∨
      (10 ≤ d ∧ d ≤ 32 ∧ Even d) ∨
      33 ≤ d := by
  by_cases hlo : d ≤ 4
  · exact Or.inl (by omega)
  · by_cases hhigh : 33 ≤ d
    · exact Or.inr (Or.inr (Or.inr (Or.inr hhigh)))
    · by_cases he : Even d
      · by_cases hsmall : d ≤ 8
        · obtain ⟨k,hk⟩ := he
          exact Or.inr (Or.inl ⟨by omega,hsmall,⟨k,hk⟩⟩)
        · obtain ⟨k,hk⟩ := he
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,⟨k,hk⟩⟩)))
      · let k := d / 2
        have hodd : d=2*k+1 := by
          have hmod : d % 2 ≠ 0 := by
            intro hm
            exact he ⟨k, by unfold k; omega⟩
          unfold k
          omega
        exact Or.inr (Or.inr (Or.inl ⟨k,by omega,by omega,hodd⟩))
#print axioms positive_dimension_partition
end ShellCanonicalIso
