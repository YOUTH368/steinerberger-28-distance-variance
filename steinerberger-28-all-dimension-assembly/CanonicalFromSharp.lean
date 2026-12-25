/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Bridge from an exact attained sharp-value/equality-orbit characterization
(such as the public d=5 certificate) to the common shell statement. -/
theorem canonicalShellAt_from_sharp (v : ℝ≥0∞) (a b : ℝ) (C : ℝ≥0∞)
    (ha : 0<a) (hab : a<b)
    (hB : fixedCompetitor v (squaredShell (E:=E) a b))
    (hsharp : ∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
      C ≤ pairExtendedVariance (fixedUniform v S) ∧
      (pairExtendedVariance (fixedUniform v S) = C ↔
        ∃ z : E, S =ᵐ[(volume : Measure E)] (fun x : E => x-z) ⁻¹' squaredShell a b))
    (hnoconvex : ∀ K : Set E, Convex ℝ K →
      ¬ (K =ᵐ[(volume : Measure E)] squaredShell a b)) :
    CanonicalShellAt (E:=E) v := by
  let B : Set E := squaredShell a b
  have hBval : pairExtendedVariance (fixedUniform v B) = C :=
    (hsharp B hB.1 hB.2.1).2.mpr ⟨0,by simp [B]; exact Filter.EventuallyEq.rfl⟩
  refine ⟨a,b,ha,hab,hB,?_,?_⟩
  · intro S hSm hSv
    exact hBval.le.trans (hsharp S hSm hSv).1
  · intro S hSm hSv hOpt
    have hEq : pairExtendedVariance (fixedUniform v S) = C :=
      le_antisymm ((hOpt B hB.1 hB.2.1).trans hBval.le) (hsharp S hSm hSv).1
    obtain ⟨z,hz⟩ := (hsharp S hSm hSv).2.mp hEq
    refine ⟨⟨z,hz⟩,?_⟩
    intro K hK hKS
    let K' : Set E := (fun x : E => x+z) ⁻¹' K
    have hK' : Convex ℝ K' := by
      intro x hx y hy p q hp hq hpq
      change (p • x + q • y)+z ∈ K
      have hx' : x+z ∈ K := hx
      have hy' : y+z ∈ K := hy
      have hh := hK hx' hy' hp hq hpq
      have h : p • (x+z)+q • (y+z)=(p • x+q • y)+z := by
        simp only [smul_add]
        rw [add_add_add_comm, ← add_smul, hpq, one_smul]
      rwa [h] at hh
    apply hnoconvex K' hK'
    have hp := measurePreserving_add_right (volume : Measure E) z
    filter_upwards [hp.quasiMeasurePreserving.tendsto_ae.eventually (hKS.trans hz)] with x hx
    change (x+z ∈ K) = (x+z-z ∈ squaredShell a b) at hx
    change (x+z ∈ K) = (x ∈ squaredShell a b)
    simpa only [add_sub_cancel_right] using hx

end ShellCanonicalIso
#print axioms ShellCanonicalIso.canonicalShellAt_from_sharp
