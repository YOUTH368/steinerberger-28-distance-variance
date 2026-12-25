/- SPDX-License-Identifier: MIT -/
import CanonicalIsometry
set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal
namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A uniform law on any positive finite-volume Borel set has strictly positive
extended pair-distance variance, without assuming finite second moments. -/
theorem fixedUniform_extendedVariance_pos (v : ℝ≥0∞) (hv : v ≠ 0) (hvt : v ≠ ∞)
    (S : Set E) (hS : (volume : Measure E) S = v) :
    0 < pairExtendedVariance (fixedUniform v S) := by
  let μ := fixedUniform v S
  let _ : IsProbabilityMeasure μ := fixedUniform_probability v hv hvt S hS
  let f := fun p : E×E => ‖p.1-p.2‖
  have hf : Measurable f := by unfold f; fun_prop
  by_contra! hn
  have hz : evariance f (μ.prod μ) = 0 := le_antisymm hn bot_le
  have hae := (evariance_eq_zero_iff hf.aemeasurable).mp hz
  let a := ∫ p, f p ∂(μ.prod μ)
  have hslice : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f (x,y) = a := Measure.ae_ae_of_ae_prod hae
  obtain ⟨x,hx⟩ := hslice.exists
  have hmem : ∀ᵐ y ∂μ, y ∈ sphere x a := by
    filter_upwards [hx] with y hy
    rw [mem_sphere,dist_eq_norm]
    rw [norm_sub_rev]
    exact hy
  have hnull : μ (sphere x a) = 0 := by
    unfold μ fixedUniform
    have hh : (volume : Measure E) (sphere x a) = 0 := Measure.addHaar_sphere volume x a
    apply le_antisymm _ bot_le
    calc
      _ ≤ (v⁻¹ • (volume : Measure E)) (sphere x a) := Measure.restrict_le_self _
      _ = 0 := by rw [Measure.smul_apply,smul_eq_mul,hh,mul_zero]
  have hnot : ∀ᵐ y ∂μ, y ∉ sphere x a := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  have hfalse : ∀ᵐ y ∂μ, False := by filter_upwards [hmem,hnot] with y h1 h2; exact h2 h1
  obtain ⟨_, hf⟩ := hfalse.exists
  exact hf

#print axioms fixedUniform_extendedVariance_pos
end ShellCanonicalIso
