/- SPDX-License-Identifier: MIT -/
import InballCenterSetError
import ActualSymmetricUniformSupportSlack
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a near-extremal centrally symmetric sharp body, the entire feasible center
region for inscribed balls of radius 1-th converges in moving-axis Hausdorff
distance to the exact ball-slab intersection. The level t>D is strict. -/
theorem asymptotic_optimal_twoTip_center_sets
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (t:ℝ) (ht:dimensionNegativeDepth E<t) :
    (∀ᶠ i in l, (scaledInballCenters (closure (K i)) (unitHausdorff (K i)) t).Nonempty) ∧
    Tendsto (fun i=>hausdorffDist
      (scaledInballCenters (closure (K i)) (unitHausdorff (K i)) t)
      (inballTwoTipCenters (e i) (dimensionNegativeDepth E) t)) l (𝓝 0) := by
  let D := dimensionNegativeDepth E
  let m := D
  have hD : 0<D := dimension_negative_depth_positive hd
  have ht0 : 0<t := by change m<t at ht; dsimp [m] at ht; linarith only [ht,hD]
  have htGap : 0<t-m := sub_pos.mpr ht
  have hR : 0<t+1 := by linarith only [ht0]
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/t by positivity))
  have hAll (ε:ℝ) (hε:0<ε) : ∀ᶠ i in l,
      (scaledInballCenters (closure (K i)) (unitHausdorff (K i)) t).Nonempty ∧
      hausdorffDist (scaledInballCenters (closure (K i)) (unitHausdorff (K i)) t)
        (inballTwoTipCenters (e i) D t)≤ε := by
    let η : ℝ := min ((t-m)/2) (ε*(t-m)/(4*(t+1)))
    have hη : 0<η := lt_min (by positivity)
      (div_pos (mul_pos hε htGap) (by positivity))
    have hηsmall : η≤t-m := (min_le_left _ _).trans (by linarith only [htGap])
    have hηmul : η*(4*(t+1))≤ε*(t-m) :=
      (le_div_iff₀ (by positivity : 0<4*(t+1))).1 (min_le_right _ _)
    have hErr : 2*(t+1)*(η/(t-m))≤ε := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ htGap).2
      nlinarith only [hηmul,mul_nonneg hη.le hR.le]
    have hUnif := symmetric_asymptotic_optimal_uniformSupportSlack e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex (t+1) η hR.le hη
    filter_upwards [hAdm,hPos,hApex,hSmall,hUnif] with i ha hp hap hs hu
    obtain ⟨hc,hcv,_,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
    have hne : (closure (K i)).Nonempty := ⟨_,hap⟩
    have hs' := (lt_div_iff₀ ht0).mp hs
    have hr : 0≤1-t*unitHausdorff (K i) := by linarith only [hs']
    have hh := twoTip_center_set_error (closure (K i)) hc hcv hne (e i) (he i)
      hp hD.le ht hr hη.le hηsmall ho hu
    exact ⟨hh.1,hh.2.2.trans hErr⟩
  refine ⟨(hAll 1 (by norm_num)).mono (fun _ h=>h.1),?_⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hAll (ε/2) (by positivity)] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg]
  linarith only [hi.2,hε]

#print axioms asymptotic_optimal_twoTip_center_sets
end SharpMomentGeometry
