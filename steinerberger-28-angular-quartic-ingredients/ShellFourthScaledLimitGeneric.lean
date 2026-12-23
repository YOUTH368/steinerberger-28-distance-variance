/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace ShellVarianceFourth

/-- From a fifth-order absolute remainder to the actual fourth coefficient
limit. Abstract sequences: the conclusion does not assert the remainder. -/
theorem fourth_scaled_limit_generic (t F P : ℕ→ℝ) (C K : ℝ)
    (htpos : ∀ n,0<t n) (ht : Tendsto t atTop (𝓝 0))
    (hE : ∀ᶠ n in atTop, |F n-(P n+(t n)^4*C)|≤K*(t n)^5) :
    Tendsto (fun n=>(F n-P n)/(t n)^4) atTop (𝓝 C) := by
  let E (n : ℕ) := (F n-P n)/(t n)^4-C
  have hE' : ∀ᶠ n in atTop, |E n|≤K*t n := by
    filter_upwards [hE] with n hn
    have hp := htpos n
    unfold E
    rw [show (F n-P n)/(t n)^4-C=(F n-(P n+(t n)^4*C))/(t n)^4 by field_simp [hp.ne']; ring]
    rw [abs_div,abs_of_pos (pow_pos hp 4)]
    apply (div_le_iff₀ (pow_pos hp 4)).mpr
    calc
      _ ≤ K*(t n)^5 := hn
      _ = K*t n*(t n)^4 := by ring
  have hKt : Tendsto (fun n=>K*t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul ht
  have hE0 : Tendsto E atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hE') hKt
  have h := hE0.add (tendsto_const_nhds (x:=C))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  exact sub_add_cancel _ _

/-- An independent optimizing value gain adds to the fixed-base limit.
The fourth coefficient remains a conditional consequence of both limits. -/
theorem fourth_scaled_limit_with_gain_generic (t Fmin F P : ℕ→ℝ) (C G : ℝ)
    (hF : Tendsto (fun n=>(F n-P n)/(t n)^4) atTop (𝓝 C))
    (hG : Tendsto (fun n=>(Fmin n-F n)/(t n)^4) atTop (𝓝 G)) :
    Tendsto (fun n=>(Fmin n-P n)/(t n)^4) atTop (𝓝 (G+C)) := by
  apply (hG.add hF).congr'
  filter_upwards with n
  ring

#print axioms fourth_scaled_limit_generic
#print axioms fourth_scaled_limit_with_gain_generic
end ShellVarianceFourth
