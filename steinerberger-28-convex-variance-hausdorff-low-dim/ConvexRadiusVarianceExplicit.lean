/- SPDX-License-Identifier: MIT -/
import ConvexRadiusVarianceCriterion
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-polynomial global circumradius estimate, no deficit restriction. -/
theorem convex_radius_variance_explicit_of_criterion
    (hd : 0 < Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0<r ∧
      let B := closedBall a r
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      let d : ℝ := Module.finrank ℝ E
      (volume : Measure E) B = (volume : Measure E) K ∧
        ∀ x ∈ closure K, VB*‖x-a‖^2 ≤ 8*d^2*VK*(d/(d+2)*r^2) := by
  dsimp only
  let a := ∫ z : E, z ∂normalizedVolume K
  let n := Module.finrank ℝ E
  let d : ℝ := n
  have hd1 : 1≤d := by
    unfold d n
    exact_mod_cast (show 1≤Module.finrank ℝ E by omega)
  have hdpos : 0<d := by linarith
  let t := 1/(2*d)
  have ht : 0<t := by unfold t; positivity
  have ht1 : t<1 := by
    dsimp [t]; apply (div_lt_iff₀ (by positivity : 0<2*d)).mpr; linarith
  have hpow : (1/2:ℝ)≤(1-t)^n := by
    have h := one_add_mul_le_pow (show (-2:ℝ)≤ -t by linarith) n
    have he : d*t=1/2 := by dsimp [t]; field_simp [hdpos.ne']
    change 1+d*(-t)≤(1+ -t)^n at h
    rw [mul_neg,he] at h
    norm_num at h
    simpa only [sub_eq_add_neg] using h
  obtain ⟨r,hr,hV,hR⟩ := convex_radius_variance_of_criterion hd hAnalytic K hConv hvol hfin
  let B := closedBall a r
  let VB := pairDistanceVariance (normalizedVolume B)
  let VK := pairDistanceVariance (normalizedVolume K)
  have hVB : 0≤VB := haarPairDistanceVariance_closedBall_nonneg a r hr
  refine ⟨r,hr,hV,?_⟩
  intro x hx
  have h := hR x hx t ht ht1
  change VB*((1-t)^n*t^2*‖x-a‖^2)≤VK*(d/(d+2)*r^2) at h
  have h' := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg t)) (sq_nonneg ‖x-a‖)) hVB).trans h
  have hcoef : (1/2:ℝ)*t^2=(8*d^2)⁻¹ := by
    dsimp [t]; field_simp [hdpos.ne']; ring
  rw [hcoef] at h'
  change VB*‖x-a‖^2≤8*d^2*VK*(d/(d+2)*r^2)
  have hpositive : 0<8*d^2 := by positivity
  have h'' := mul_le_mul_of_nonneg_left h' hpositive.le
  calc
    _ = (8*d^2)*(VB*((8*d^2)⁻¹*‖x-a‖^2)) := by
      field_simp [hpositive.ne']
    _ ≤ _ := h''
    _ = _ := by ring
#print axioms convex_radius_variance_explicit_of_criterion
end ConvexDistancePolar
