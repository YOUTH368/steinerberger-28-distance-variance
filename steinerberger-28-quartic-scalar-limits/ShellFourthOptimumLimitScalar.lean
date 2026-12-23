/- SPDX-License-Identifier: MIT -/
import ShellFourthScaledLimitGeneric
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology
namespace ShellVarianceFourth

/-- Integer-dimensional reciprocal time converts a fifth-order bound to
an absolute quartic coefficient. -/
theorem dimension_fourth_scaled_limit (F P : ℕ→ℝ) (C K : ℝ)
    (hE : ∀ᶠ n in atTop, |F n-(P n+(1/((n:ℝ)+1))^4*C)|≤K*(1/((n:ℝ)+1))^5) :
    Tendsto (fun n : ℕ=>((n:ℝ)+1)^4*(F n-P n)) atTop (𝓝 C) := by
  let t (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0<t n := by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := fourth_scaled_limit_generic t F P C K hp ht hE
  apply h.congr'
  filter_upwards with n
  have hn : ((n:ℝ)+1) ≠ 0 := by positivity
  dsimp [t]
  field_simp [hn]

/-- The small-radius-expansion condition on a fixed compact parameter
eventually holds in every sufficiently large integer dimension. -/
theorem dimension_eventually_small {U : ℝ} (hU : 0≤U) :
    ∀ᶠ n : ℕ in atTop, 2≤n ∧ 2*(1/((n:ℝ)+1))*U≤1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*U+3)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N:ℝ)≤n := by exact_mod_cast hn
  constructor
  · have hh : (2:ℝ)≤n := by linarith
    exact_mod_cast hh
  · rw [show 2*(1/((n:ℝ)+1))*U=(2*U)/((n:ℝ)+1) by ring,
      div_le_one (by positivity)]
    linarith

/-- Absolute optimum quartic coefficient is the sum of the fixed-reference
coefficient and optimizing value gain (each limit independently required). -/
theorem dimension_fourth_min_gain (Fmin F P : ℕ→ℝ) (C G : ℝ)
    (hF : Tendsto (fun n : ℕ=>((n:ℝ)+1)^4*(F n-P n)) atTop (𝓝 C))
    (hG : Tendsto (fun n : ℕ=>((n:ℝ)+1)^4*(Fmin n-F n)) atTop (𝓝 G)) :
    Tendsto (fun n : ℕ=>((n:ℝ)+1)^4*(Fmin n-P n)) atTop (𝓝 (G+C)) := by
  apply (hG.add hF).congr'
  filter_upwards with n
  ring

#print axioms dimension_fourth_scaled_limit
#print axioms dimension_eventually_small
#print axioms dimension_fourth_min_gain
end ShellVarianceFourth
