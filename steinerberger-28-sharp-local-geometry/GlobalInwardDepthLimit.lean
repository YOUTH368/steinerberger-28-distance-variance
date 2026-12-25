/- SPDX-License-Identifier: MIT -/
import NegativeRadialDepthActual
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Supremal normalized inward radial deficiency, truncated at the exact
Hausdorff scale. Strict nonmembership defines an open threshold family,
so no attainment of the supremum is imposed. -/
def inwardRadialDepth (C:Set E) (h:ℝ) : ℝ :=
  sSup {τ:ℝ | τ∈Icc (0:ℝ) 1 ∧ ∃ f:E, ‖f‖=1 ∧ (1-τ*h)•f∉C}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inward_ray_mono (C:Set E) (hc:Convex ℝ C) (hzero:(0:E)∈C)
    {h s t:ℝ} (hh:0<h) (hh1:h<1) (hst:s≤t) (ht:t≤1) (f:E)
    (hm:(1-s*h)•f∈C) : (1-t*h)•f∈C := by
  have ha : 0<1-s*h := by nlinarith [mul_le_mul_of_nonneg_right (hst.trans ht) hh.le]
  have hb : 0≤1-t*h := by nlinarith [mul_le_mul_of_nonneg_right ht hh.le]
  let q := (1-t*h)/(1-s*h)
  have hq0 : 0≤q := div_nonneg hb ha.le
  have hq1 : q≤1 := (div_le_one ha).2 (by nlinarith [mul_le_mul_of_nonneg_right hst hh.le])
  have hmix := hc hm hzero hq0 (sub_nonneg.mpr hq1) (by ring : q+(1-q)=1)
  rw [smul_zero,add_zero,smul_smul] at hmix
  have hEq : q*(1-s*h)=1-t*h := by unfold q; exact div_mul_cancel₀ _ ha.ne'
  rwa [hEq] at hmix

/-- Fixed-threshold all-direction upper/lower statements determine the
actual supremal normalized inward radial deficiency. -/
theorem inward_radial_depth_tendsto_of_thresholds
    (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hUpper:∀ τ:ℝ,dimensionNegativeDepth E<τ→τ≤1→
      ∀ᶠ i in l,∀ f:E,‖f‖=1→(1-τ*unitHausdorff (K i))•f∈closure (K i))
    (hLower:∀ τ:ℝ,0<τ→τ<dimensionNegativeDepth E→
      ∀ᶠ i in l,∃ f:E,‖f‖=1 ∧ (1-τ*unitHausdorff (K i))•f∉closure (K i)) :
    Tendsto (fun i=>inwardRadialDepth (closure (K i)) (unitHausdorff (K i))) l
      (𝓝 (dimensionNegativeDepth E)) := by
  let D := dimensionNegativeDepth E
  have hD0 : 0<D := dimension_negative_depth_positive hd
  have hD1 : D<1 := dimension_negative_depth_lt_one hd
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min (ε/2) (min (D/2) ((1-D)/2))
  have hδ : 0<δ := by unfold δ; positivity
  have hδε : δ≤ε/2 := min_le_left _ _
  have hδD : δ≤D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ≤(1-D)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLo : 0<D-δ := by linarith
  have hHi : D+δ≤1 := by linarith
  have hUp := hUpper (D+δ) (by linarith) hHi
  have hLow := hLower (D-δ) hLo (by linarith)
  filter_upwards [hAdm,hPos,hSmall,hUp,hLow] with i ha hp hs hu hl
  let h := unitHausdorff (K i)
  let C := closure (K i)
  let S : Set ℝ := {τ:ℝ | τ∈Icc (0:ℝ) 1 ∧ ∃ f:E, ‖f‖=1 ∧ (1-τ*h)•f∉C}
  obtain ⟨hc,hcv,hi,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hzero : (0:E)∈C := hi (by rw [mem_closedBall,dist_self]; linarith)
  have hnon : D-δ∈S := by
    exact ⟨⟨hLo.le,by linarith⟩,hl⟩
  have hb : BddAbove S := ⟨1,fun t ht=>ht.1.2⟩
  have hLower' : D-δ≤sSup S := le_csSup hb hnon
  have hUpper' : sSup S≤D+δ := by
    apply csSup_le ⟨_,hnon⟩
    intro t ht
    by_contra! hgt
    obtain ⟨ht01,f,hf,hm⟩ := ht
    exact hm (inward_ray_mono C hcv hzero hp (by linarith) hgt.le ht01.2 f (hu f hf))
  rw [Real.dist_eq]
  change |sSup S-D|<ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- In every dimension at least two, the genuine supremal inward
deficiency divided by the actual Hausdorff height converges to
1/(d(d+2)) for the unrestricted sharp class. -/
theorem asymptotic_optimal_global_inward_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>inwardRadialDepth (closure (K i)) (unitHausdorff (K i))) l
      (𝓝 (dimensionNegativeDepth E)) := by
  obtain ⟨hUp,hLow⟩ := asymptotic_optimal_global_negative_depth_thresholds e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  exact inward_radial_depth_tendsto_of_thresholds hd K hAdm hPos hH hUp hLow

/-- The same deepest normalized radial deviation for the symmetric sharp
class, even though its total variance coefficient is doubled. -/
theorem symmetric_asymptotic_optimal_global_inward_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>inwardRadialDepth (closure (K i)) (unitHausdorff (K i))) l
      (𝓝 (dimensionNegativeDepth E)) := by
  obtain ⟨hUp,hLow⟩ := symmetric_asymptotic_optimal_global_negative_depth_thresholds e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  exact inward_radial_depth_tendsto_of_thresholds hd K hAdm hPos hH hUp hLow

#print axioms inward_ray_mono
#print axioms inward_radial_depth_tendsto_of_thresholds
#print axioms asymptotic_optimal_global_inward_depth_limit
#print axioms symmetric_asymptotic_optimal_global_inward_depth_limit
end SharpMomentGeometry
