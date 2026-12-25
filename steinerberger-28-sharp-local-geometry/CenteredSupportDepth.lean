/- SPDX-License-Identifier: MIT -/
import FreeInball
import SupportAxisActual
import CenteredInradiusDepthLimit
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Exact equality between signed support slack at the origin and the
previously defined centered inradius, whenever the origin is in C. -/
theorem centeredSupportSlack_eq_centeredInradius (C : Set E) (hc : IsCompact C)
    (hcv : Convex ℝ C) (h0 : (0:E)∈C) (e₀ : E) (he₀ : ‖e₀‖=1) :
    bodySupportSlack C 0 = centeredInradius C := by
  have hne : C.Nonempty := ⟨0,h0⟩
  have h0r : 0≤bodySupportSlack C 0 :=
    (closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ 0 (le_refl (0:ℝ))).1 (by
      rw [closedBall_zero]
      exact singleton_subset_iff.mpr h0)
  have hBall := (closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ 0 h0r).2 le_rfl
  have hg : IsGreatest {r : ℝ | 0≤r ∧ closedBall (0:E) r⊆C} (bodySupportSlack C 0) := by
    refine ⟨⟨h0r,hBall⟩,?_⟩
    rintro r ⟨hr,hrB⟩
    exact (closedBall_subset_iff_supportSlack C hc hcv hne e₀ he₀ 0 hr).1 hrB
  exact hg.csSup_eq.symm

/-- At the origin the support slack is the ordinary minimum supporting
height; in particular the minimum is attained. -/
theorem centeredSupportSlack_attains (C : Set E) (hc : IsCompact C)
    (hne : C.Nonempty) (e₀ : E) (he₀ : ‖e₀‖=1) :
    ∃ u : E, ‖u‖=1 ∧ bodySupportSlack C 0=bodySupport C u := by
  obtain ⟨u,hu,hEq,_⟩ := bodySupportSlack_attains C hc hne e₀ he₀ 0
  exact ⟨u,hu,by simpa using hEq⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Actual normalized Hausdorff sharp sequences, expressed in minimum
support slack coordinates rather than the previous radius definition. -/
theorem asymptotic_optimal_centeredSupportSlack_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-bodySupportSlack (closure (K i)) 0)/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  have hDepth := asymptotic_optimal_centered_inradius_depth_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  apply hDepth.congr'
  filter_upwards [hAdm,hPos,hSmall] with i ha hp hs
  obtain ⟨hc,hcv,hi,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have h0 : (0:E)∈closure (K i) := hi (mem_closedBall_self (by linarith))
  rw [centeredSupportSlack_eq_centeredInradius _ hc hcv h0 e₀ he₀]

theorem symmetric_asymptotic_optimal_centeredSupportSlack_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-bodySupportSlack (closure (K i)) 0)/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E)) := by
  have hDepth := symmetric_asymptotic_optimal_centered_inradius_depth_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  apply hDepth.congr'
  filter_upwards [hAdm,hPos,hSmall] with i ha hp hs
  obtain ⟨hc,hcv,hi,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have h0 : (0:E)∈closure (K i) := hi (mem_closedBall_self (by linarith))
  rw [centeredSupportSlack_eq_centeredInradius _ hc hcv h0 e₀ he₀]

/-- Every unit minimizing support normal of the actual sharp body
eventually lies in the shrinking positive apex patch. -/
theorem asymptotic_optimal_support_min_axis_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ᶠ i in l, ∀ u : E, ‖u‖=1 →
      bodySupportSlack (closure (K i)) 0=bodySupport (closure (K i)) u →
      ‖e i-u‖≤10*Real.sqrt (unitHausdorff (K i)) := by
  let D := dimensionNegativeDepth E
  let τ := D/2
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hτ0 : 0<τ := by unfold τ; linarith
  have hτ1 : τ≤1 := by unfold τ; linarith
  have hDepth := asymptotic_optimal_centeredSupportSlack_depth_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  have hLow := hDepth.eventually (Ioi_mem_nhds (show τ<D by unfold τ; linarith))
  have hBand := asymptotic_optimal_support_axis_band e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ0 hτ1
  filter_upwards [hPos,hLow,hBand] with i hp hlow hband
  intro u hu hmin
  by_contra! haway
  have hh := (hband u hu haway).1
  have hlt := (lt_div_iff₀ hp).1 hlow
  linarith

theorem symmetric_asymptotic_optimal_support_min_projective_bound
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ᶠ i in l, ∀ u : E, ‖u‖=1 →
      bodySupportSlack (closure (K i)) 0=bodySupport (closure (K i)) u →
      min ‖e i-u‖ ‖(-e i)-u‖≤10*Real.sqrt (unitHausdorff (K i)) := by
  let D := dimensionNegativeDepth E
  let τ := D/2
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hτ0 : 0<τ := by unfold τ; linarith
  have hτ1 : τ≤1 := by unfold τ; linarith
  have hDepth := symmetric_asymptotic_optimal_centeredSupportSlack_depth_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hLow := hDepth.eventually (Ioi_mem_nhds (show τ<D by unfold τ; linarith))
  have hBand := symmetric_asymptotic_optimal_support_projective_band e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ0 hτ1
  filter_upwards [hPos,hLow,hBand] with i hp hlow hband
  intro u hu hmin
  by_contra! haway
  have hh := (hband u hu haway).1
  have hlt := (lt_div_iff₀ hp).1 hlow
  linarith

#print axioms centeredSupportSlack_eq_centeredInradius
#print axioms asymptotic_optimal_centeredSupportSlack_depth_limit
#print axioms symmetric_asymptotic_optimal_centeredSupportSlack_depth_limit
#print axioms asymptotic_optimal_support_min_axis_bound
#print axioms symmetric_asymptotic_optimal_support_min_projective_bound
end SharpMomentGeometry
