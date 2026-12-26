/- SPDX-License-Identifier: MIT -/
import CanonicalScaleShape
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An actual canonical shape theorem at physical volume one implies
the very same canonical shape theorem at every positive finite volume.
The proof carries the equality orbit and nonconvexity, not just value. -/
theorem canonicalShapeAt_of_unit
    (hd : 0 < Module.finrank ℝ E) (h : CanonicalShapeAt (E:=E) 1)
    (v : ℝ≥0∞) (hv : v≠0) (hvt : v≠∞) :
    CanonicalShapeAt (E:=E) v := by
  let d := Module.finrank ℝ E
  let s := v.toReal ^ ((d:ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos (ENNReal.toReal_pos hv hvt) _
  have hspow : s^d = v.toReal := Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hd.ne'
  have hmass : dilationMass (E:=E) s 1 = v := by
    unfold dilationMass
    rw [mul_one,hspow,ENNReal.ofReal_toReal hvt]
  obtain ⟨a,b,ha,hab,hdphase,_,hB,_,hmin,hnc⟩ :=
    canonicalShapeAt_scaled (E:=E) 1 one_ne_zero ENNReal.one_ne_top hs h
  rw [hmass] at hB hmin hnc
  have h2 : 0 < s^2 := sq_pos_of_pos hs
  have hphase : s^2*a=0 ↔ Module.finrank ℝ E≤4 := by
    rw [mul_eq_zero,or_iff_right h2.ne',hdphase]
  refine ⟨s^2*a,s^2*b,mul_nonneg h2.le ha,mul_lt_mul_of_pos_left hab h2,hphase,hB,?_,?_,?_⟩
  · intro S hS hSv
    exact (hmin S hS hSv).1
  · intro S hS hSv
    let B := squaredShell (E:=E) (s^2*a) (s^2*b)
    have he := (hmin S hS hSv).2
    constructor
    · intro hopt
      apply he.mp
      exact le_antisymm (hopt B hB.1 hB.2.1) (hmin S hS hSv).1
    · intro ht T hT hTv
      rw [he.mpr ht]
      exact (hmin T hT hTv).1
  · intro S hS hSv hd' hopt K hK
    apply hnc S hS hSv hd'
      (le_antisymm (hopt _ hB.1 hB.2.1) (hmin S hS hSv).1) K hK

#print axioms canonicalShapeAt_of_unit
end ShellCanonicalIso
