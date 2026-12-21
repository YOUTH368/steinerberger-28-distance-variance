/- SPDX-License-Identifier: MIT -/
import ActualKernelContinuity
import UnitIntervalDoubleError

set_option warningAsError true
noncomputable section
open MeasureTheory Set Metric VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

def radius (n : ℕ) (v : ℝ) := v ^ (((n : ℝ)+1)⁻¹)

def cubic (d B : ℝ) :=
  1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))-315*B^6/(1024*(d*(d+2)*(d+4)))

/-- A continuous extension of the approximation off the integration window.
On the positive-volume shell window the max has no effect. -/
def shellApprox (n : ℕ) (u : ℝ) (p : ℝ × ℝ) : ℝ :=
  let r := radius n p.1
  let s := radius n p.2
  let S := r^2+s^2
  Real.sqrt S * cubic ((n:ℝ)+1) (2*r*s/max ((radius n u)^2) S)

theorem continuous_shellApprox {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Continuous (shellApprox n u) := by
  have hR : Continuous (radius n) := Real.continuous_rpow_const (by positivity)
  have hpos : 0 < radius n u := Real.rpow_pos_of_pos hu _
  have hb : Continuous (fun p : ℝ × ℝ => 2*radius n p.1*radius n p.2 /
      max ((radius n u)^2) ((radius n p.1)^2+(radius n p.2)^2)) := by
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro p
    exact ne_of_gt ((sq_pos_of_pos hpos).trans_le (le_max_left _ _))
  unfold shellApprox cubic
  dsimp only
  fun_prop (disch := positivity)

/-- The pointwise error between the angular approximation and the true
two-sphere mean, uniformly on the radial volume square. -/
theorem shellApprox_point_error {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u)
    {v w : ℝ} (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) :
    let d : ℝ := (n:ℝ)+1
    let K := 2*radius n (u+1)*(105/(4*(d*(d+2)*(d+4)*(d+6))))
    0 ≤ shellApprox n u (v,w) - angularVolumeKernel (Space n) v w ∧
        shellApprox n u (v,w) - angularVolumeKernel (Space n) v w ≤ K := by
  let d : ℝ := (n:ℝ)+1
  let r := radius n v
  let s := radius n w
  let S := r^2+s^2
  let B := 2*r*s/S
  let R := radius n (u+1)
  let C := 105/(4*(d*(d+2)*(d+4)*(d+6)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := Real.rpow_pos_of_pos (hu.trans_le hv.1) _
  have hs : 0 < s := Real.rpow_pos_of_pos (hu.trans_le hw.1) _
  have hU : 0 < radius n u := Real.rpow_pos_of_pos hu _
  have hmin : radius n u ≤ r := Real.rpow_le_rpow hu.le hv.1 (inv_nonneg.mpr hd.le)
  have hmax : max ((radius n u)^2) S = S := by
    apply max_eq_right
    dsimp [S]
    nlinarith [sq_nonneg s, mul_nonneg (sub_nonneg.mpr hmin) (add_nonneg hr.le hU.le)]
  have hrR : r ≤ R := Real.rpow_le_rpow (hu.trans_le hv.1).le hv.2 (inv_nonneg.mpr hd.le)
  have hsR : s ≤ R := Real.rpow_le_rpow (hu.trans_le hw.1).le hw.2 (inv_nonneg.mpr hd.le)
  have hSR : Real.sqrt S ≤ 2*R := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · dsimp [S]
      nlinarith [sq_nonneg R, mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hr.le (hr.le.trans hrR)),
        mul_nonneg (sub_nonneg.mpr hsR) (add_nonneg hs.le (hs.le.trans hsR))]
  have hB : B^8 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg B) (ShellAngleKernel.ratio_abs_le_one hr hs) 8
    rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^8), one_pow] at h
  have hp : shellApprox n u (v,w) = Real.sqrt S * cubic d B := by
    unfold shellApprox
    dsimp only
    rw [hmax]
  obtain ⟨h₀,h₁⟩ := ShellAngleKernel.fixed_radii_distance_mean_error hn hr hs
  have ha : angularVolumeKernel (Space n) v w =
      ∫ ω : sphere (0:Space n) 1, ∫ η : sphere (0:Space n) 1, ‖r • ω.1 - s • η.1‖
      ∂sphereLaw (Space n) ∂sphereLaw (Space n) := by
    unfold angularVolumeKernel
    rw [finrank_space]
    simp only [Nat.cast_add, Nat.cast_one, r, s, radius]
  dsimp only
  rw [hp, ha]
  refine ⟨h₀, h₁.trans ?_⟩
  change Real.sqrt S * (105*B^8/(4*(d*(d+2)*(d+4)*(d+6)))) ≤ 2*R*C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [show 105*B^8/(4*(d*(d+2)*(d+4)*(d+6))) = C*B^8 by dsimp [C]; ring]
  exact mul_le_mul hSR (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hC)
    (by positivity) (by linarith)

theorem shell_mean_cubic_error {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    let d : ℝ := (n:ℝ)+1
    let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
    let M := innerSpaceMean (volumeShellMeasure (Space n) u (u+1))
      (volumeShellMeasure (Space n) u (u+1))
    0 ≤ P-M ∧ P-M ≤ 2*radius n (u+1)*(105/(4*(d*(d+2)*(d+4)*(d+6)))) := by
  dsimp only
  rw [shell_pair_mean_volume_coordinates (Space n) hu.le]
  have hf := continuous_angularVolumeKernel n
  have hg := continuous_shellApprox hu n
  exact double_integral_error
    (fun v _ => (hf.comp (by fun_prop : Continuous (fun t : ℝ => (v,t)))).intervalIntegrable _ _)
    (fun v _ => (hg.comp (by fun_prop : Continuous (fun t : ℝ => (v,t)))).intervalIntegrable _ _)
    ((continuous_unitWindow_kernel _ hf u).intervalIntegrable _ _)
    ((continuous_unitWindow_kernel _ hg u).intervalIntegrable _ _)
    (fun v hv w hw => shellApprox_point_error hn hu hv hw)

#print axioms shell_mean_cubic_error
end VarianceRadialError
