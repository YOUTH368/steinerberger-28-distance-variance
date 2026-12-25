/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Metric
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Signed linearization remainder for one Euclidean distance kernel. -/
def distanceKernelRemainder (v e:E) (s:ℝ) : ℝ :=
  ‖v+s•e‖-‖v‖-s*(⟪v,e⟫/‖v‖)

theorem radialKernelSlope_abs_le_one (v e:E) (he:‖e‖=1) :
    |⟪v,e⟫/‖v‖|≤1 := by
  by_cases hv:v=0
  · simp [hv]
  · rw [abs_div,abs_of_nonneg (norm_nonneg v)]
    apply (div_le_one (norm_pos_iff.mpr hv)).2
    simpa [he] using abs_real_inner_le_norm v e

theorem distanceKernelRemainder_coarse (v e:E) (he:‖e‖=1) (s:ℝ) :
    |distanceKernelRemainder v e s|≤2* |s| := by
  have hR : |‖v+s•e‖-‖v‖|≤|s| := by
    have H := abs_norm_sub_norm_le (v+s•e) v
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,he,mul_one] at H
    exact H
  have hI := radialKernelSlope_abs_le_one v e he
  unfold distanceKernelRemainder
  calc
    _ ≤ |‖v+s•e‖-‖v‖|+|s*(⟪v,e⟫/‖v‖)| := abs_sub _ _
    _ ≤ |s|+|s| *1 := by rw [abs_mul]; exact add_le_add hR (mul_le_mul_of_nonneg_left hI (abs_nonneg _))
    _ = _ := by ring

/-- Away from the single singular point, the exact remainder is
nonnegative and bounded by s²/(2‖v‖), by the elementary norm-square
identity. This avoids differentiating the norm twice. -/
theorem distanceKernelRemainder_fine (v e:E) (he:‖e‖=1) (s:ℝ)
    (hv:0<‖v‖) :
    0≤distanceKernelRemainder v e s ∧
      distanceKernelRemainder v e s≤s^2/(2*‖v‖) := by
  let Δ := ‖v+s•e‖-‖v‖
  have hΔ : |Δ|≤|s| := by
    have H := abs_norm_sub_norm_le (v+s•e) v
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,he,mul_one] at H
    exact H
  have hΔsq : Δ^2≤s^2 := by
    have H := (sq_le_sq₀ (abs_nonneg Δ) (abs_nonneg s)).2 hΔ
    rwa [sq_abs,sq_abs] at H
  have hNorm : ‖v+s•e‖^2=‖v‖^2+2*s*⟪v,e⟫+s^2 := by
    rw [norm_add_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
    ring
  have hEq : distanceKernelRemainder v e s=(s^2-Δ^2)/(2*‖v‖) := by
    unfold distanceKernelRemainder Δ
    field_simp [hv.ne']
    nlinarith only [hNorm]
  rw [hEq]
  exact ⟨div_nonneg (sub_nonneg.mpr hΔsq) (by positivity),
    div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg Δ)) (by positivity)⟩

/-- Uniform near/far bound for a chosen splitting radius q>0. -/
theorem distanceKernelRemainder_far_abs (v e:E) (he:‖e‖=1) (s q:ℝ)
    (hq:0<q) (hv:q≤‖v‖) :
    |distanceKernelRemainder v e s|≤s^2/(2*q) := by
  have hF := distanceKernelRemainder_fine v e he s (hq.trans_le hv)
  rw [abs_of_nonneg hF.1]
  exact hF.2.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left hv (by norm_num)))

end ConvexDistancePolar
#print axioms ConvexDistancePolar.radialKernelSlope_abs_le_one
#print axioms ConvexDistancePolar.distanceKernelRemainder_coarse
#print axioms ConvexDistancePolar.distanceKernelRemainder_fine
#print axioms ConvexDistancePolar.distanceKernelRemainder_far_abs
