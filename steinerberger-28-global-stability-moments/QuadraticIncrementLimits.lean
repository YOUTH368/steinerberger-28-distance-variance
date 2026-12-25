/- SPDX-License-Identifier: MIT -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace VarianceQuantitativeConcavity

/-- Quantitative strengthening of the previous strict-increment lemma:
a positive second-order replacement margin gives a definite quadratic
local growth rate, even without a C² objective. -/
theorem quadratic_increment_of_replacement_limits
    (V I J M : ℝ → ℝ) {u m C j s : ℝ}
    (hid : ∀ᶠ h : ℝ in 𝓝[≠] 0, V (u+h)-V u=2*I h+2*m*J h-(M h)^2)
    (hI : ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[≠] 0, C-ε ≤ I h / h^2)
    (hJ : Tendsto (fun h => J h/h^2) (𝓝[≠] 0) (𝓝 j))
    (hM : Tendsto (fun h => M h/h) (𝓝[≠] 0) (𝓝 s))
    (hpositive : 0 < 2*C+2*m*j-s^2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, κ*h^2 ≤ V (u+h)-V u := by
  let ε := (2*C+2*m*j-s^2)/4
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  have hL : Tendsto (fun h => (2*m)*(J h/h^2)-(M h/h)^2) (𝓝[≠] 0)
      (𝓝 ((2*m)*j-s^2)) := (hJ.const_mul (2*m)).sub (hM.pow 2)
  have hL' : ∀ᶠ h : ℝ in 𝓝[≠] 0, 2*m*j-s^2-ε < (2*m)*(J h/h^2)-(M h/h)^2 :=
    hL.eventually_const_lt (by linarith)
  filter_upwards [hid,hI ε hε,hL',self_mem_nhdsWithin] with h he hIh hLh hh
  have hh₀ : h ≠ 0 := hh
  have hh₂ : 0 < h^2 := sq_pos_of_ne_zero hh₀
  have hpos : ε ≤ 2*(I h/h^2)+(2*m)*(J h/h^2)-(M h/h)^2 := by
    unfold ε at hIh hLh ⊢
    linarith only [hIh,hLh,hpositive]
  have he' : (V (u+h)-V u)/h^2=2*(I h/h^2)+(2*m)*(J h/h^2)-(M h/h)^2 := by
    rw [he,div_pow]
    ring
  rw [← he'] at hpos
  exact (le_div_iff₀ hh₂).mp hpos

#print axioms quadratic_increment_of_replacement_limits
end VarianceQuantitativeConcavity
