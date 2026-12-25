/- SPDX-License-Identifier: MIT -/
import SupportAxisCore
import SymmetricNegativeRadialLevelAxisBound
import NegativeRadialUnitAnnulus
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- All supporting heights outside the genuine shrinking apex patch
are between the two fixed radial test levels, uniformly in direction. -/
theorem asymptotic_optimal_support_axis_band
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (τ:ℝ) (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      10*Real.sqrt (unitHausdorff (K i))<‖e i-u‖ →
      1-τ*unitHausdorff (K i)≤bodySupport (closure (K i)) u ∧
        bodySupport (closure (K i)) u≤1+τ*unitHausdorff (K i) := by
  have hNeg := asymptotic_optimal_negative_radial_axis_bound e₀ he₀ hd K
    hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hRad := asymptotic_optimal_positive_radial_axis_bound e₀ he₀ hd K
    hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hAdm,hPos,hApex,hNeg,hRad,hSmall] with i ha hp hap hneg hrad hs
  intro u hu haw
  obtain ⟨hc,_,_,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  constructor
  · have hpt : (1-τ*unitHausdorff (K i))•u∈closure (K i) := by
      by_contra hno
      exact (not_le_of_gt haw) (hneg u hu hno)
    exact bodySupport_lower_of_radial _ hc hne u hu _ hpt
  · by_contra! hEx
    obtain ⟨f,r,hf,hr,hpt,huf⟩ := bodySupport_excess_direction _ hc hne u hu hp hs.le hτ ho hEx
    have hef := hrad f r hf hr hpt
    have htri : ‖e i-u‖≤‖e i-f‖+‖u-f‖ := by
      rw [norm_sub_rev u f]
      have hh := norm_add_le (e i-f) (f-u)
      rwa [sub_add_sub_cancel] at hh
    linarith

/-- The antipodal version of the same shrinking support patch estimate. -/
theorem symmetric_asymptotic_optimal_support_projective_band
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (τ:ℝ) (hτ:0<τ) (hτ1:τ≤1) :
    ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      10*Real.sqrt (unitHausdorff (K i))<min ‖e i-u‖ ‖(-e i)-u‖ →
      1-τ*unitHausdorff (K i)≤bodySupport (closure (K i)) u ∧
        bodySupport (closure (K i)) u≤1+τ*unitHausdorff (K i) := by
  have hNeg := symmetric_asymptotic_optimal_negative_radial_projective_bound e₀ he₀ hd K
    hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hRad := symmetric_asymptotic_optimal_positive_radial_projective_bound e₀ he₀ hd K
    hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hAdm,hPos,hApex,hNeg,hRad,hSmall] with i ha hp hap hneg hrad hs
  intro u hu haw
  obtain ⟨hc,_,_,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
  constructor
  · have hpt : (1-τ*unitHausdorff (K i))•u∈closure (K i) := by
      by_contra hno
      exact (not_le_of_gt haw) (hneg u hu hno)
    exact bodySupport_lower_of_radial _ hc hne u hu _ hpt
  · by_contra! hEx
    obtain ⟨f,r,hf,hr,hpt,huf⟩ := bodySupport_excess_direction _ hc hne u hu hp hs.le hτ ho hEx
    have hef := hrad f r hf hr hpt
    have htri (a:E) : ‖a-u‖≤‖a-f‖+‖u-f‖ := by
      rw [norm_sub_rev u f]
      have hh := norm_add_le (a-f) (f-u)
      rwa [sub_add_sub_cancel] at hh
    rcases le_total ‖e i-f‖ ‖(-e i)-f‖ with hel|her
    · rw [min_eq_left hel] at hef
      have huE := htri (e i)
      have haE := haw.trans_le (min_le_left _ _)
      linarith
    · rw [min_eq_right her] at hef
      have huE := htri (-e i)
      have haE := haw.trans_le (min_le_right _ _)
      linarith

/-- Off-tip supporting heights are uniformly 1+o(h) in any fixed
positive angular neighborhood complement. -/
theorem asymptotic_optimal_support_away_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (ρ ε:ℝ) (hρ:0<ρ) (hε:0<ε) :
    ∀ᶠ i in l, ∀ u:E, ‖u‖=1 → ρ≤‖e i-u‖ →
      |bodySupport (closure (K i)) u-1|≤ε*unitHausdorff (K i) := by
  let τ := min ε (1:ℝ)
  have hτ : 0<τ := lt_min hε (by norm_num)
  have hτ1 : τ≤1 := min_le_right _ _
  have hτε : τ≤ε := min_le_left _ _
  have hBand := asymptotic_optimal_support_axis_band e₀ he₀ hd K hAdm hPos hH hRatio e he hApex τ hτ hτ1
  have hSmall := ten_sqrt_eventually_small _ hPos hH ρ hρ
  filter_upwards [hPos,hBand,hSmall] with i hp hb hs
  intro u hu haway
  obtain ⟨hlo,hhi⟩ := hb u hu (hs.trans_le haway)
  have hm := mul_le_mul_of_nonneg_right hτε hp.le
  rw [abs_le]
  constructor <;> linarith

theorem symmetric_asymptotic_optimal_support_away_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (ρ ε:ℝ) (hρ:0<ρ) (hε:0<ε) :
    ∀ᶠ i in l, ∀ u:E, ‖u‖=1 → ρ≤min ‖e i-u‖ ‖(-e i)-u‖ →
      |bodySupport (closure (K i)) u-1|≤ε*unitHausdorff (K i) := by
  let τ := min ε (1:ℝ)
  have hτ : 0<τ := lt_min hε (by norm_num)
  have hτ1 : τ≤1 := min_le_right _ _
  have hτε : τ≤ε := min_le_left _ _
  have hBand := symmetric_asymptotic_optimal_support_projective_band e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex τ hτ hτ1
  have hSmall := ten_sqrt_eventually_small _ hPos hH ρ hρ
  filter_upwards [hPos,hBand,hSmall] with i hp hb hs
  intro u hu haway
  obtain ⟨hlo,hhi⟩ := hb u hu (hs.trans_le haway)
  have hm := mul_le_mul_of_nonneg_right hτε hp.le
  rw [abs_le]
  constructor <;> linarith

#print axioms asymptotic_optimal_support_axis_band
#print axioms symmetric_asymptotic_optimal_support_projective_band
#print axioms asymptotic_optimal_support_away_uniform
#print axioms symmetric_asymptotic_optimal_support_away_uniform
end SharpMomentGeometry
