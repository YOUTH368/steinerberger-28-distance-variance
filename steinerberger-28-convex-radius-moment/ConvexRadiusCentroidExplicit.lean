/- SPDX-License-Identifier: MIT -/
import ConvexRadiusCentroidMoment
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A convenient uniform polynomial bound, using Bernoulli at t=1/(2d). -/
theorem convex_centroid_radius_sq_le_eight_dim_sq_moment
    (K : Set E) (hK : IsClosed K) (hcv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞)
    (hd : 0<Module.finrank ℝ E) (x : E) (hx : x∈K) :
    let a := ∫ z : E, z ∂normalizedVolume K
    ‖x-a‖^2 ≤ 8*(Module.finrank ℝ E:ℝ)^2*(∫ z : E, ‖z-a‖^2 ∂normalizedVolume K) := by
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
  have h := convex_centroid_radius_moment K hK hcv hvol hfin x hx t ht ht1
  change (1-t)^n*t^2*‖x-a‖^2≤_ at h
  have h' := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg t)) (sq_nonneg ‖x-a‖)).trans h
  have hcoef : (1/2:ℝ)*t^2=(8*d^2)⁻¹ := by
    dsimp [t]; field_simp [hdpos.ne']; ring
  rw [hcoef] at h'
  change ‖x-a‖^2≤8*d^2*_
  have hpositive : 0<8*d^2 := by positivity
  have h'' := mul_le_mul_of_nonneg_left h' hpositive.le
  rw [←mul_assoc,mul_inv_cancel₀ hpositive.ne',one_mul] at h''
  exact h''
#print axioms convex_centroid_radius_sq_le_eight_dim_sq_moment
end ConvexDistancePolar
