import OverlapCoupling

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff
noncomputable section
namespace GlobalVarianceStability
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Squared quadratic optimal-transport cost, as the infimum of actual
coupling integrals. For probability laws with finite second moments this
is the standard squared 2-Wasserstein distance. We use this definition
without asserting metric-space properties. -/
def couplingSquaredCost (μ ν : Measure E) : ℝ≥0∞ :=
  sInf {w : ℝ≥0∞ | ∃ γ : Measure (E×E),
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
    w = ∫⁻ z, distCost z ∂γ}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem couplingSquaredCost_le {μ ν : Measure E} (γ : Measure (E×E))
    (hF : γ.map Prod.fst = μ) (hS : γ.map Prod.snd = ν) :
    couplingSquaredCost μ ν ≤ ∫⁻ z, distCost z ∂γ := by
  apply sInf_le
  exact ⟨γ,hF,hS,rfl⟩

theorem restricted_set_squared_transport_bound (μ : Measure E) {A S : Set E}
    (hmA : MeasurableSet A) (hmS : MeasurableSet S)
    (hA : μ A=1) (hS : μ S=1) :
    couplingSquaredCost (μ.restrict A) (μ.restrict S) ≤
      2*(∫⁻ x in A ∆ S, radialCost x ∂μ) := by
  obtain ⟨γ,_,hF,hR,hC⟩ := restricted_set_coupling μ hmA hmS hA hS
  exact (couplingSquaredCost_le γ hF hR).trans hC

theorem restricted_set_squared_transport_tendsto_zero (μ : Measure E) {A : ℕ → Set E} {S : Set E}
    (hmA : ∀ n, MeasurableSet (A n)) (hmS : MeasurableSet S)
    (hA : ∀ n, μ (A n)=1) (hS : μ S=1)
    (h₂A : ∀ n, IntegrableOn (fun x : E => ‖x‖^2) (A n) μ)
    (h₂S : IntegrableOn (fun x : E => ‖x‖^2) S μ)
    (B : ℝ) (hB : 0≤B) (hBound : ∀ x ∈ S, ‖x‖^2 ≤ B)
    (hΔ : Tendsto (fun n => μ (A n ∆ S)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ∫ x : E in A n, ‖x‖^2 ∂μ) atTop
      (𝓝 (∫ x : E in S, ‖x‖^2 ∂μ))) :
    Tendsto (fun n => couplingSquaredCost (μ.restrict (A n)) (μ.restrict S))
      atTop (𝓝 0) := by
  obtain ⟨Γ,hΓ,hlim⟩ := restricted_set_coupling_tendsto_zero μ hmA hmS hA hS
    h₂A h₂S B hB hBound hΔ hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => couplingSquaredCost_le (Γ n) (hΓ n).2.1 (hΓ n).2.2)

#print axioms restricted_set_squared_transport_bound
#print axioms restricted_set_squared_transport_tendsto_zero
end GlobalVarianceStability
