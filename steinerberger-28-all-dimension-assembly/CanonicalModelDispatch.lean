/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry

set_option warningAsError true
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ShellCanonicalIso
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

/-- No auxiliary ambient-model assumption: equal finite real Hilbert dimensions
give a linear isometry via their standard orthonormal bases. -/
def sameFinrankIsometry (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    E ≃ₗᵢ[ℝ] F :=
  (((stdOrthonormalBasis ℝ E).reindex (finCongr h)).repr).trans
    ((stdOrthonormalBasis ℝ F).repr.symm)

theorem canonicalShellAt_iff_finrank_eq
    (h : Module.finrank ℝ E = Module.finrank ℝ F) (v : ℝ≥0∞)
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    CanonicalShellAt (E:=E) v ↔ CanonicalShellAt (E:=F) v :=
  canonicalShellAt_iff_isometry (sameFinrankIsometry h) v hv hvt

/-- This is the concrete model used by the public d=6–11 shell packages,
with d=n+1. The d=5 package has a different concrete transverse model;
its canonical property is transported here using equal finrank. -/
abbrev ProductModel (n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

theorem finrank_productModel (n : ℕ) : Module.finrank ℝ (ProductModel n) = n+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).finrank_eq,
    Module.finrank_prod, Module.finrank_self]
  simp

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
theorem canonicalShellAt_of_productModel {n : ℕ}
    (h : Module.finrank ℝ E = n+1) (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hModel : CanonicalShellAt (E:=ProductModel n) v) :
    CanonicalShellAt (E:=E) v :=
  (canonicalShellAt_iff_finrank_eq ((finrank_productModel n).trans h.symm) v hv hvt).mp hModel

/-- Exact dimension split for assembling the independent prior canonical shell
packages. The hypotheses are the existing model/ambient coverage statements;
this theorem is a strict dispatch and isometry bridge, not a standalone
proof of those source package hypotheses. -/
theorem canonicalShellAt_dispatch (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (hd : 5 ≤ Module.finrank ℝ E)
    (h5 : CanonicalShellAt (E:=ProductModel 4) v)
    (h6 : CanonicalShellAt (E:=ProductModel 5) v)
    (h7 : CanonicalShellAt (E:=ProductModel 6) v)
    (h8 : CanonicalShellAt (E:=ProductModel 7) v)
    (h9 : CanonicalShellAt (E:=ProductModel 8) v)
    (h11 : CanonicalShellAt (E:=ProductModel 10) v)
    (hEven : ∀ k : ℕ, 5 ≤ k → k ≤ 16 → Module.finrank ℝ E = 2*k →
      CanonicalShellAt (E:=E) v)
    (hOdd : ∀ k : ℕ, 6 ≤ k → k ≤ 15 → Module.finrank ℝ E = 2*k+1 →
      CanonicalShellAt (E:=E) v)
    (hHigh : 33 ≤ Module.finrank ℝ E → CanonicalShellAt (E:=E) v) :
    CanonicalShellAt (E:=E) v := by
  by_cases hge : 33 ≤ Module.finrank ℝ E
  · exact hHigh hge
  by_cases he5 : Module.finrank ℝ E = 5
  · exact canonicalShellAt_of_productModel he5 v hv hvt h5
  by_cases he6 : Module.finrank ℝ E = 6
  · exact canonicalShellAt_of_productModel he6 v hv hvt h6
  by_cases he7 : Module.finrank ℝ E = 7
  · exact canonicalShellAt_of_productModel he7 v hv hvt h7
  by_cases he8 : Module.finrank ℝ E = 8
  · exact canonicalShellAt_of_productModel he8 v hv hvt h8
  by_cases he9 : Module.finrank ℝ E = 9
  · exact canonicalShellAt_of_productModel he9 v hv hvt h9
  by_cases he11 : Module.finrank ℝ E = 11
  · exact canonicalShellAt_of_productModel he11 v hv hvt h11
  by_cases heven : Module.finrank ℝ E % 2 = 0
  · exact hEven (Module.finrank ℝ E / 2) (by omega) (by omega) (by omega)
  · exact hOdd (Module.finrank ℝ E / 2) (by omega) (by omega) (by omega)

end ShellCanonicalIso

#print axioms ShellCanonicalIso.sameFinrankIsometry
#print axioms ShellCanonicalIso.canonicalShellAt_iff_finrank_eq
#print axioms ShellCanonicalIso.finrank_productModel
#print axioms ShellCanonicalIso.canonicalShellAt_of_productModel
#print axioms ShellCanonicalIso.canonicalShellAt_dispatch
