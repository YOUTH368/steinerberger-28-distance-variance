/- SPDX-License-Identifier: MIT -/
import CenteredSupportDepth
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An actual total choice of unit minimizing support normal on a sharp
sequence; the minimum property is eventual, with a harmless fallback at
indices outside the normalized admissibility hypotheses. -/
theorem asymptotic_optimal_support_min_select
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∃ u:ι→E, (∀ i,‖u i‖=1) ∧
      (∀ᶠ i in l,bodySupportSlack (closure (K i)) 0=bodySupport (closure (K i)) (u i)) ∧
      Tendsto (fun i=>‖e i-u i‖) l (𝓝 0) := by
  classical
  have hGood : ∀ᶠ i in l, IsCompact (closure (K i)) ∧ (closure (K i)).Nonempty := by
    filter_upwards [hAdm,hPos,hApex] with i ha hp hap
    exact ⟨(unit_admissible_closure_annulus (K i) ha hp).1,⟨_,hap⟩⟩
  have hChoice (i:ι) : ∃ u:E, ‖u‖=1 ∧ (IsCompact (closure (K i)) ∧
      (closure (K i)).Nonempty →
        bodySupportSlack (closure (K i)) 0=bodySupport (closure (K i)) u) := by
    by_cases hi : IsCompact (closure (K i)) ∧ (closure (K i)).Nonempty
    · obtain ⟨u,hu,hEq⟩ := centeredSupportSlack_attains _ hi.1 hi.2 e₀ he₀
      exact ⟨u,hu,fun _=>hEq⟩
    · exact ⟨e₀,he₀,fun h=>False.elim (hi h)⟩
  choose u hu huEq using hChoice
  have hMin : ∀ᶠ i in l,bodySupportSlack (closure (K i)) 0=bodySupport (closure (K i)) (u i) :=
    hGood.mono (fun i hi=>huEq i hi)
  have hBound := asymptotic_optimal_support_min_axis_bound e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  refine ⟨u,hu,hMin,?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hMin,hBound,ten_sqrt_eventually_small _ hPos hH ε hε] with i hm hb hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (hb (u i) (hu i) hm).trans_lt hs

/-- Symmetry gives exact equality of free and centered radii on the
actual closure, and hence the same first-order centered deficit. -/
theorem symmetric_asymptotic_optimal_freeInradius_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-freeInradius (closure (K i)))/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  have hDepth := symmetric_asymptotic_optimal_centered_inradius_depth_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  apply hDepth.congr'
  filter_upwards [hAdm,hSym,hPos] with i ha hsy hp
  obtain ⟨_,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hSymC := originSymmetric_closure (K i) hsy
  have heq : freeInradius (closure (K i))=centeredInradius (closure (K i)) :=
    symmetric_freeInradius_eq_centeredSup _ hcv hSymC
  rw [heq]

#print axioms asymptotic_optimal_support_min_select
#print axioms symmetric_asymptotic_optimal_freeInradius_depth_limit
end SharpMomentGeometry
