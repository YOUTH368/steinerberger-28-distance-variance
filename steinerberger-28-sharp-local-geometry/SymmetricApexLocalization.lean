/- SPDX-License-Identifier: MIT -/
import SymmetricApexExistence
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine opposite attaining directions and localization of the actual
weighted radial defect for every symmetric asymptotically sharp family.
No assumption supplying the attaining axes or moment saturation. -/
theorem symmetric_asymptotic_optimal_two_apex_localization
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀))) :
    ∃ e:ι→E, (∀ i,‖e i‖=1) ∧
      (∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i) ∧
        (1+unitHausdorff (K i))•(-e i)∈closure (K i)) ∧
      Tendsto (fun i=>localAmbientPatchMoment (closure (K i)) (e i) (unitHausdorff (K i)))
        l (𝓝 (outwardSharpMomentCoefficient e₀)) ∧
      Tendsto (fun i=>localAmbientPatchMoment (closure (K i)) (-e i) (unitHausdorff (K i)))
        l (𝓝 (outwardSharpMomentCoefficient e₀)) ∧
      Tendsto (fun i=>symmetricAmbientPatchRemainderMoment (closure (K i)) (e i) (unitHausdorff (K i)))
        l (𝓝 0) := by
  classical
  let P := fun i:ι=>∃ e:E,‖e‖=1 ∧ (1+unitHausdorff (K i))•e∈closure (K i) ∧
      (1+unitHausdorff (K i))•(-e)∈closure (K i)
  let e := fun i:ι=>if hi:P i then Classical.choose hi else e₀
  have he : ∀ i,‖e i‖=1 := by
    intro i
    unfold e
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · exact he₀
  have hApex : ∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i) ∧
      (1+unitHausdorff (K i))•(-e i)∈closure (K i) := by
    filter_upwards [symmetric_asymptotic_optimal_eventual_outward e₀ he₀ hd K hAdm hSym hPos hH hRatio] with i hi
    have hP : P i := hi
    unfold e
    rw [dif_pos hP]
    exact (Classical.choose_spec hP).2
  have hEx := symmetric_asymptotic_optimal_patch_exhaustion e₀ he₀ hd K hAdm hSym hPos hH hRatio e he
    (hApex.mono fun _ H=>H.1)
  exact ⟨e,he,hApex,hEx⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_two_apex_localization
