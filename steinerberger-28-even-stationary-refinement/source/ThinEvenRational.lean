/- SPDX-License-Identifier: MIT -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Ring.Parity

set_option warningAsError true

namespace VarianceShellSeries

/-- Exact cutoffs for the thin-shell stationary window. The rank-six cutoff
is 4/5 (not the earlier minimizer cutoff 3/4); ranks 8 and 10–32 use the
specified existing rational cutoffs. The value outside the range is only a
totalization. -/
def thinEvenCutoffNumerator : ℕ → ℕ
  | 6 => 800
  | 8 => 850
  | 10 => 860
  | 12 => 895
  | 14 => 915
  | 16 => 930
  | 18 => 940
  | 20 => 950
  | 22 => 960
  | 24 => 965
  | 26 => 970
  | 28 => 975
  | 30 => 975
  | 32 => 980
  | _ => 0

def thinEvenCutoffQ (d : ℕ) : ℚ := (thinEvenCutoffNumerator d : ℚ) / 1000

def thinEvenDeltaQ (c : ℚ) : ℚ := (1-c)/(1+c)

/-- Purely rational finite endpoint bound, with no angular or radial
assumptions. Its application to an actual shell requires separate analytic
inequalities and monotonicity lemmas. -/
theorem thinEven_rational_certificate_half {k : ℕ} (hlo : 3 ≤ k) (hhi : k ≤ 16) :
    let d := 2*k
    let c := thinEvenCutoffQ d
    let δ := thinEvenDeltaQ c
    0 < c ∧ c < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < 1-c^d ∧
      (1+δ^2)*(1-(((1-δ^2)/(1+δ^2))^2/(8*(d:ℚ))))^2 *
        (1+δ*(1+c^d)/(1-c^d))/(1+1/(d:ℚ)) < 1 := by
  dsimp only
  interval_cases k <;> norm_num [thinEvenCutoffQ,thinEvenCutoffNumerator,thinEvenDeltaQ]

theorem thinEven_rational_certificate {d : ℕ} (hlo : 6 ≤ d) (hhi : d ≤ 32)
    (he : Even d) :
    let c := thinEvenCutoffQ d
    let δ := thinEvenDeltaQ c
    0 < c ∧ c < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < 1-c^d ∧
      (1+δ^2)*(1-(((1-δ^2)/(1+δ^2))^2/(8*(d:ℚ))))^2 *
        (1+δ*(1+c^d)/(1-c^d))/(1+1/(d:ℚ)) < 1 := by
  obtain ⟨k,hk⟩ := he
  have h3 : 3 ≤ k := by omega
  have h16 : k ≤ 16 := by omega
  have hd : d = 2*k := by omega
  rw [hd]
  exact thinEven_rational_certificate_half h3 h16

#print axioms thinEven_rational_certificate_half
#print axioms thinEven_rational_certificate
end VarianceShellSeries
