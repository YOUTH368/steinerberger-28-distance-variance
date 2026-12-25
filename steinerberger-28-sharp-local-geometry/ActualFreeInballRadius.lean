/- SPDX-License-Identifier: MIT -/
import FreeInballRadiusLimit
import SupportMinSelection
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact support-localization hypotheses for the actual sharp unrestricted
body class, including its minimum support deficit. -/
theorem actual_sharp_support_localization_budget
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    let C := fun i=>closure (K i)
    let h := fun i=>unitHausdorff (K i)
    let D := dimensionNegativeDepth E
    (∀ᶠ i in l,IsCompact (C i) ∧ Convex ℝ (C i) ∧ (C i).Nonempty) ∧
    (∀ η:ℝ, 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      1-(D+η)*h i≤bodySupport (C i) u) ∧
    (∀ η:ℝ, 0<η → ∀ᶠ i in l, ∃ u:E, ‖u‖=1 ∧ ‖u-e i‖≤η ∧
      bodySupport (C i) u≤1-(D-η)*h i) ∧
    (∀ ρ η:ℝ, 0<ρ → 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      ρ≤‖u-e i‖ → 1-η*h i≤bodySupport (C i) u ∧
      bodySupport (C i) u≤1+η*h i) ∧
    (∀ᶠ i in l,∀ u:E, ‖u‖=1 → bodySupport (C i) u≤1+h i) := by
  let C := fun i=>closure (K i)
  let h := fun i=>unitHausdorff (K i)
  let D := dimensionNegativeDepth E
  have hC:∀ᶠ i in l, IsCompact (C i) ∧ Convex ℝ (C i) ∧ (C i).Nonempty := by
    filter_upwards [hAdm,hPos,hApex] with i ha hp hap
    obtain ⟨hc,hcv,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
    exact ⟨hc,hcv,⟨_,hap⟩⟩
  have hDepth := asymptotic_optimal_centeredSupportSlack_depth_limit e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  obtain ⟨u,hu,hEq,hDir⟩ := asymptotic_optimal_support_min_select e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  refine ⟨hC,?_,?_,?_,?_⟩
  · intro η hη
    have hHigh := hDepth.eventually (Iio_mem_nhds (show D<D+η by linarith))
    filter_upwards [hC,hPos,hHigh] with i hc hp hhigh
    intro v hv
    have hh' := (div_lt_iff₀ hp).mp hhigh
    have hsl := bodySupportSlack_le (C i) hc.1 hc.2.2 e₀ he₀ 0 v hv
    rw [inner_zero_right,sub_zero] at hsl
    linarith
  · intro η hη
    have hLow := hDepth.eventually (Ioi_mem_nhds (show D-η<D by linarith))
    have hClose := hDir.eventually (Iio_mem_nhds hη)
    filter_upwards [hPos,hEq,hLow,hClose] with i hp heq hlow hclose
    have hh := (lt_div_iff₀ hp).mp hlow
    refine ⟨u i,hu i,?_,?_⟩
    · rw [norm_sub_rev]; exact hclose.le
    · linarith
  · intro ρ η hρ hη
    have haw := asymptotic_optimal_support_away_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApex ρ η hρ hη
    filter_upwards [haw] with i hi
    intro v hv hfar
    have hh := hi v hv (by simpa [norm_sub_rev] using hfar)
    rw [abs_le] at hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · filter_upwards [hAdm,hPos,hC] with i ha hp hc
    intro v hv
    obtain ⟨_,_,_,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
    apply bodySupport_le_of_forall _ hc.1 hc.2.2
    intro y hy
    have hnorm := ho hy
    rw [mem_closedBall,dist_zero_right] at hnorm
    have hh := real_inner_le_norm v y
    rw [hv,one_mul] at hh
    exact hh.trans hnorm

/-- Actual largest free inscribed-ball deficit is half the centered
deficit for unrestricted asymptotically sharp convex bodies. -/
theorem asymptotic_optimal_freeInradius_depth_limit
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    Tendsto (fun i=>(1-freeInradius (closure (K i)))/unitHausdorff (K i)) l
      (𝓝 (dimensionNegativeDepth E/2)) := by
  obtain ⟨hC,hmin,hup,haw,_⟩ :=
    actual_sharp_support_localization_budget e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  exact freeInradius_depth_limit_of_support_localization (fun i=>closure (K i))
    (fun i=>unitHausdorff (K i)) e (dimension_negative_depth_positive hd).le hC hPos he hmin hup haw

end SharpMomentGeometry
#print axioms SharpMomentGeometry.actual_sharp_support_localization_budget
#print axioms SharpMomentGeometry.asymptotic_optimal_freeInradius_depth_limit
