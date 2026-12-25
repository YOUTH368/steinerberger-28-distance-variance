/- SPDX-License-Identifier: MIT -/
import CouplingInf
set_option warningAsError true
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace GlobalVarianceStability
variable {E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Push an arbitrary coupling forward by the same translation on both
coordinates: exact marginals and squared distance cost are preserved. -/
theorem translated_coupling_cost (μ ν : Measure E) (γ : Measure (E×E))
    (hF:γ.map Prod.fst=μ) (hS:γ.map Prod.snd=ν) (q:E) :
    let f : E→E := fun x=>x+q
    let T : E×E→E×E := fun z=>(z.1+q,z.2+q)
    (γ.map T).map Prod.fst=μ.map f ∧
    (γ.map T).map Prod.snd=ν.map f ∧
    (∫⁻ z,distCost z ∂(γ.map T))=∫⁻ z,distCost z ∂γ := by
  dsimp only
  let f : E→E := fun x=>x+q
  let T : E×E→E×E := fun z=>(z.1+q,z.2+q)
  have hf : Measurable f := by unfold f; fun_prop
  have hT : Measurable T := by unfold T; fun_prop
  change (γ.map T).map Prod.fst=μ.map f ∧
    (γ.map T).map Prod.snd=ν.map f ∧
    (∫⁻ z,distCost z ∂(γ.map T))=∫⁻ z,distCost z ∂γ
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hT,←hF,Measure.map_map hf measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hT,←hS,Measure.map_map hf measurable_snd]
    rfl
  · rw [lintegral_map measurable_distCost hT]
    apply lintegral_congr
    intro z
    simp [T,distCost,dist_eq_norm]

theorem couplingSquaredCost_translate_le (μ ν:Measure E) (q:E) :
    couplingSquaredCost (μ.map (fun x=>x+q)) (ν.map (fun x=>x+q))≤couplingSquaredCost μ ν := by
  apply le_sInf
  rintro w ⟨γ,hF,hS,rfl⟩
  have h := translated_coupling_cost μ ν γ hF hS q
  exact (couplingSquaredCost_le (γ.map (fun z:E×E=>(z.1+q,z.2+q))) h.1 h.2.1).trans_eq h.2.2

/-- The infimum over actual coupling integrals is translation invariant,
including extended-valued costs. No transport existence or metric
triangle inequality is assumed. -/
theorem couplingSquaredCost_translate (μ ν:Measure E) (q:E) :
    couplingSquaredCost (μ.map (fun x=>x+q)) (ν.map (fun x=>x+q))=couplingSquaredCost μ ν := by
  apply le_antisymm (couplingSquaredCost_translate_le μ ν q)
  have h := couplingSquaredCost_translate_le (μ.map (fun x=>x+q)) (ν.map (fun x=>x+q)) (-q)
  have hf : Measurable (fun x:E=>x+q) := by fun_prop
  have hg : Measurable (fun x:E=>x+-q) := by fun_prop
  have hInv (ρ:Measure E) : (ρ.map (fun x=>x+q)).map (fun x=>x+-q)=ρ := by
    rw [Measure.map_map hg hf]
    have he : (fun x:E=>x+-q)∘(fun x:E=>x+q) = id := by funext x; simp [Function.comp_apply,add_assoc]
    rw [he]
    exact Measure.map_id'
  rwa [hInv μ,hInv ν] at h

end GlobalVarianceStability
#print axioms GlobalVarianceStability.translated_coupling_cost
#print axioms GlobalVarianceStability.couplingSquaredCost_translate_le
#print axioms GlobalVarianceStability.couplingSquaredCost_translate
