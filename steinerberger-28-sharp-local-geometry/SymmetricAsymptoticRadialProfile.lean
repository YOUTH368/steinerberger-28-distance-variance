/- SPDX-License-Identifier: MIT -/
import OutwardTopRadialExcess
import SymmetricAsymptoticFullUniform
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual squared radial excess on the normalized upper graph converges
locally uniformly to the explicit calibrated signed radial profile. -/
theorem symmetric_asymptotic_optimal_radial_profile_locally_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R:ℝ) (hR:0≤R) (ε:ℝ) (hε:0<ε) :
    ∀ᶠ i in l, ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
      |normalizedTopSquaredRadialExcess (axisProductBody (closure (K i)) (e i) (he i))
          (unitHausdorff (K i)) x-calibratedRadialExcessProfile (e i) x|<ε := by
  let H := fun i=>unitHausdorff (K i)
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  let c := (1+T^2/2)/T
  let M := 2 + |c| * R+R^2/2
  have hM : 0<M := by unfold M; positivity
  let η := min (ε/2) 1
  have hη : 0<η := lt_min (by positivity) zero_lt_one
  have hProf := symmetric_asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    (max T R) (le_max_left _ _) η hη
  have hSmall := hH.eventually (Iio_mem_nhds (show 0<ε/M^2 by positivity))
  filter_upwards [hProf,hSmall,hPos] with i hprof hsmall hp
  intro x hx
  let P := axisProductBody (closure (K i)) (e i) (he i)
  let z := normalizedTopHeight P (H i) x
  let a := calibratedFullTopProfile (e i) x
  have hza : |z-a|<η := hprof x (hx.trans (le_max_right _ _))
  have ha : |a|≤M-1 := by
    have H := calibrated_full_top_abs_bound (e i) (he i) hd hR x hx
    change |a|≤1 + |c| * R+R^2/2 at H
    unfold M
    linarith
  have hz : |z|≤M := by
    have hT := abs_add_le (z-a) a
    rw [sub_add_cancel] at hT
    have h1 : η≤1 := min_le_right _ _
    linarith
  have hz2 : z^2≤M^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rwa [sq_abs] at H
  have hhsmall : H i*M^2<ε := (lt_div_iff₀ (by positivity : 0<M^2)).1 hsmall
  have hquad0 : 0≤H i*z^2/2 := div_nonneg (mul_nonneg hp.le (sq_nonneg z)) (by norm_num)
  have hquad : H i*z^2/2<ε/2 := by
    have H := mul_le_mul_of_nonneg_left hz2 hp.le
    linarith
  change |normalizedTopSquaredRadialExcess P (H i) x-calibratedRadialExcessProfile (e i) x|<ε
  rw [top_squared_radial_excess_eq P hp x]
  unfold calibratedRadialExcessProfile
  change |(z+‖x‖^2/2+H i*z^2/2)-(a+‖x‖^2/2)|<ε
  have hEq : (z+‖x‖^2/2+H i*z^2/2)-(a+‖x‖^2/2)=(z-a)+H i*z^2/2 := by ring
  rw [hEq]
  have hTri := abs_add_le (z-a) (H i*z^2/2)
  rw [abs_of_nonneg hquad0] at hTri
  have hηε : η≤ε/2 := min_le_left _ _
  linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_radial_profile_locally_uniform
