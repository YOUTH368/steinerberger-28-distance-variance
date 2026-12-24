/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticRadialProfile
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine ambient point on the upper graph in canonical coordinates. -/
def axisTopPoint (K:Set E) (e:E) (he:‖e‖=1) (h:ℝ) (x:(ℝ∙e)ᗮ) : E :=
  (canonicalAxisCoordinates e he).symm
    (top (axisProductBody K e he) (Real.sqrt h•x), Real.sqrt h•x)

/-- The signed normalized radial excess equals the actual ambient norm
expression, without replacing the genuine Euclidean coordinates. -/
theorem axis_top_point_radial_excess_eq (K:Set E) (e:E) (he:‖e‖=1)
    {h:ℝ} (hh:0<h) (x:(ℝ∙e)ᗮ) :
    (‖axisTopPoint K e he h x‖^2-1)/(2*h)=
      normalizedTopSquaredRadialExcess (axisProductBody K e he) h x := by
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data e he
  have H := hN (axisTopPoint K e he h x)
  unfold axisTopPoint at H
  rw [LinearEquiv.apply_symm_apply] at H
  change (top (axisProductBody K e he) (Real.sqrt h•x))^2+‖Real.sqrt h•x‖^2=‖axisTopPoint K e he h x‖^2 at H
  unfold normalizedTopSquaredRadialExcess
  rw [←H,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]

end OutwardTopGraph

namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For every fixed scaled transverse disk, the genuine ambient upper
graph points belong to the closure eventually, with nonnegative axial
height. No smoothness or given nonempty fibers are assumed. -/
theorem actual_axis_top_points_eventually_mem
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (R:ℝ) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x ∈ closure (K i) ∧
      0≤top (axisProductBody (closure (K i)) (e i) (he i)) (Real.sqrt (unitHausdorff (K i))•x) := by
  let H := fun i=>unitHausdorff (K i)
  have hSQ : Tendsto (fun i=>Real.sqrt (H i)) l (𝓝 0) := by
    simpa [Function.comp_def,H] using Real.continuous_sqrt.continuousAt.tendsto.comp hH
  have hSR : Tendsto (fun i=>Real.sqrt (H i)*R) l (𝓝 0) := by simpa using hSQ.mul_const R
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hSsmall := hSR.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  filter_upwards [hAdm,hPos,hSmall,hSsmall] with i ha hp hs hsr
  intro x hx
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  let F := canonicalAxisCoordinates (e i) (he i)
  let Cₚ := axisProductBody C (e i) (he i)
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hneC : C.Nonempty := by
    by_contra hn
    exact hC0 (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hHC : hausdorffDist C B=H i := rfl
  have hGeo := compact_convex_hausdorff_annulus_dichotomy C hcC hcv.closure hneC (hHC ▸ hp)
  dsimp only at hGeo
  rw [hHC] at hGeo
  obtain ⟨_,_,hN⟩ := canonicalAxisCoordinates_data (e i) (he i)
  have hcP : IsCompact Cₚ := hcC.image F.toLinearMap.continuous_of_finiteDimensional
  let y := Real.sqrt (H i)•x
  have hy : ‖y‖≤1-H i := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have H' := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (H i))
    linarith
  have hy0 : (0,y)∈Cₚ := by
    have hnorm := hN (F.symm (0,y))
    change (F (F.symm (0,y))).1^2+‖(F (F.symm (0,y))).2‖^2=‖F.symm (0,y)‖^2 at hnorm
    rw [LinearEquiv.apply_symm_apply] at hnorm
    have hxy : F.symm (0,y)∈closedBall (0:E) (1-H i) := by
      rw [mem_closedBall,dist_zero_right]
      apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0≤1-H i)).1
      have H' := pow_le_pow_left₀ (norm_nonneg _) hy 2
      simpa using hnorm.symm.trans_le (by simpa using H')
    exact ⟨F.symm (0,y),hGeo.1 hxy,F.apply_symm_apply _⟩
  have ht : (top Cₚ y,y)∈Cₚ := top_mem Cₚ hcP y ⟨0,hy0⟩
  have htop0 : 0≤top Cₚ y := le_top_of_mem Cₚ hcP hy0
  obtain ⟨p,hpC,hpF⟩ := ht
  refine ⟨?_,htop0⟩
  change F.symm (top Cₚ y,y)∈C
  rw [←hpF,F.symm_apply_apply]
  exact hpC

/-- Actual radial norm of the graph points converges to the limiting signed
radial profile, with genuine body membership uniformly on every fixed disk. -/
theorem asymptotic_optimal_actual_radial_top_profile
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x∈closure (K i) ∧
      |(‖axisTopPoint (closure (K i)) (e i) (he i) (unitHausdorff (K i)) x‖^2-1)/
        (2*unitHausdorff (K i))-calibratedRadialExcessProfile (e i) x|<ε := by
  have hMem := actual_axis_top_points_eventually_mem K hAdm hPos hH e he R
  have hProf := asymptotic_optimal_radial_profile_locally_uniform e₀ he₀ hd K hAdm hPos hH hRatio e he hApex R hR ε hε
  filter_upwards [hMem,hProf,hPos] with i hm hp hpos
  intro x hx
  refine ⟨(hm x hx).1,?_⟩
  rw [axis_top_point_radial_excess_eq _ _ _ hpos x]
  exact hp x hx

end SharpMomentGeometry
#print axioms OutwardTopGraph.axis_top_point_radial_excess_eq
#print axioms SharpMomentGeometry.actual_axis_top_points_eventually_mem
#print axioms SharpMomentGeometry.asymptotic_optimal_actual_radial_top_profile
