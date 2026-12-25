/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Pair-distance extended variance is unchanged by any translation, including
infinite second moments; no real-valued variance reduction is used. -/
theorem pairExtendedVariance_map_translate (μ : Measure E) [SFinite μ] (z : E) :
    pairExtendedVariance (μ.map (fun x : E => x + z)) = pairExtendedVariance μ := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight z
  let G : E × E ≃ᵐ E × E := T.prodCongr T
  have he : (μ.map (fun x : E => x+z)).prod (μ.map (fun x : E => x+z)) =
      (μ.prod μ).map G :=
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)
  have hnorm (p : E × E) : ‖(G p).1 - (G p).2‖ = ‖p.1-p.2‖ := by
    change ‖(p.1+z)-(p.2+z)‖ = _
    rw [add_sub_add_right_eq_sub]
  unfold pairExtendedVariance evariance
  rw [he, integral_map_equiv, lintegral_map_equiv]
  simp only [hnorm]

/-- The fixed-volume uniform law commutes with actual translation. -/
theorem fixedUniform_translate (v : ℝ≥0∞) (S : Set E) (z : E) :
    (fixedUniform v S).map (fun x : E => x+z) =
      fixedUniform v ((fun x : E => x-z) ⁻¹' S) := by
  let T : E ≃ᵐ E := MeasurableEquiv.addRight z
  have hT : (T : E → E) = fun x : E => x+z := rfl
  rw [← hT]
  unfold fixedUniform
  have hs : T ⁻¹' ((fun x : E => x-z) ⁻¹' S) = S := by
    ext x
    simp [hT]
  calc
    _ = ((v⁻¹ • (volume : Measure E)).restrict
        (T ⁻¹' ((fun x : E => x-z) ⁻¹' S))).map T := by rw [hs]
    _ = _ := by rw [← T.measurableEmbedding.restrict_map, Measure.map_smul, hT,
      (measurePreserving_add_right volume z).map_eq]

theorem fixedUniform_ae_eq (v : ℝ≥0∞) {S T : Set E}
    (h : S =ᵐ[(volume : Measure E)] T) : fixedUniform v S = fixedUniform v T := by
  unfold fixedUniform
  rw [Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_congr_set h]

/-- The exact shape converse, independent of how the canonical shell was found.
The benchmark is a genuine finite-variance competitor and all sets compared
have the same positive finite physical volume. -/
theorem canonicalShellAt_exact_iff (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (h : CanonicalShellAt (E:=E) v) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ fixedCompetitor v (squaredShell (E:=E) a b) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ≤
          pairExtendedVariance (fixedUniform v S)) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        (pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) ↔
          ∃ z : E, S =ᵐ[(volume : Measure E)]
            (fun x : E => x-z) ⁻¹' squaredShell a b)) ∧
      (∀ S : Set E, MeasurableSet S → (volume : Measure E) S = v →
        pairExtendedVariance (fixedUniform v S) =
          pairExtendedVariance (fixedUniform v (squaredShell (E:=E) a b)) →
        ∀ K : Set E, Convex ℝ K → ¬ (K =ᵐ[(volume : Measure E)] S)) := by
  obtain ⟨a,b,ha,hab,hB,hmin,hclass⟩ := h
  let B := squaredShell (E:=E) a b
  let _ := fixedUniform_probability v hv hvt B hB.2.1
  refine ⟨a,b,ha,hab,hB,hmin,?_,?_⟩
  · intro S hS hvol
    constructor
    · intro heq
      exact (hclass S hS hvol (fun T hT hTv => heq.le.trans (hmin T hT hTv))).1
    · rintro ⟨z,hz⟩
      rw [fixedUniform_ae_eq v hz, ← fixedUniform_translate v B z,
        pairExtendedVariance_map_translate]
  · intro S hS hvol heq
    exact (hclass S hS hvol (fun T hT hTv => heq.le.trans (hmin T hT hTv))).2

end ShellCanonicalIso

#print axioms ShellCanonicalIso.pairExtendedVariance_map_translate
#print axioms ShellCanonicalIso.fixedUniform_translate
#print axioms ShellCanonicalIso.fixedUniform_ae_eq
#print axioms ShellCanonicalIso.canonicalShellAt_exact_iff
