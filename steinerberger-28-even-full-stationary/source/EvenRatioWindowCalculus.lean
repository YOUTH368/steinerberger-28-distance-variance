/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace VarianceShellSeries

/-- Inverse volume-window parameter of normalized radial ratio. -/
def ratioWindow (d : ℕ) (t : ℝ) : ℝ := t^d/(1-t^d)

theorem ratioWindow_pos {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < ratioWindow d t := by
  apply div_pos (pow_pos ht.1 _)
  apply sub_pos.mpr
  simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne'

theorem ratioWindow_hasDerivAt {d : ℕ} (hd : 0<d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (ratioWindow d) ((d:ℝ)*t^(d-1)/(1-t^d)^2) t := by
  have hq : 0 < 1-t^d := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne')
  have hP := hasDerivAt_pow d t
  have hQ : HasDerivAt (fun x : ℝ => 1-x^d) (0-(d:ℝ)*t^(d-1)) t :=
    HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) hP
  have h := HasDerivAt.div hP hQ hq.ne'
  change HasDerivAt (ratioWindow d)
    (((d:ℝ)*t^(d-1)*(1-t^d)-t^d*(0-(d:ℝ)*t^(d-1)))/(1-t^d)^2) t at h
  rw [show (d:ℝ)*t^(d-1)*(1-t^d)-t^d*(0-(d:ℝ)*t^(d-1)) =
    (d:ℝ)*t^(d-1) by ring] at h
  exact h

theorem ratioWindow_deriv_pos {d : ℕ} (hd : 0<d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    0 < (d:ℝ)*t^(d-1)/(1-t^d)^2 := by
  have hq : 0 < 1-t^d := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne')
  exact div_pos (mul_pos (by exact_mod_cast hd) (pow_pos ht.1 _)) (pow_pos hq _)

#print axioms ratioWindow_pos
#print axioms ratioWindow_hasDerivAt
#print axioms ratioWindow_deriv_pos
end VarianceShellSeries
