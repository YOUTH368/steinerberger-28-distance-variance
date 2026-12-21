/- SPDX-License-Identifier: MIT -/
import ShellRadialCubic

set_option warningAsError true
noncomputable section
open MeasureTheory Set VarianceCut DistanceVariancePolar VarianceSphereHeight

namespace VarianceRadialError

theorem shellApprox_point_le {n : ℕ} {u : ℝ} (hu : 0 < u)
    {v w : ℝ} (hv : v ∈ Icc u (u+1)) (hw : w ∈ Icc u (u+1)) :
    shellApprox n u (v,w) ≤ 2 * radius n (u+1) := by
  let d : ℝ := (n:ℝ)+1
  let r := radius n v
  let s := radius n w
  let R := radius n (u+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := Real.rpow_pos_of_pos (hu.trans_le hv.1) _
  have hs : 0 < s := Real.rpow_pos_of_pos (hu.trans_le hw.1) _
  have hrR : r ≤ R := Real.rpow_le_rpow (hu.trans_le hv.1).le hv.2 (inv_nonneg.mpr hd.le)
  have hsR : s ≤ R := Real.rpow_le_rpow (hu.trans_le hw.1).le hw.2 (inv_nonneg.mpr hd.le)
  have hSR : Real.sqrt (r^2+s^2) ≤ 2*R := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg R, mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hr.le (hr.le.trans hrR)),
        mul_nonneg (sub_nonneg.mpr hsR) (add_nonneg hs.le (hs.le.trans hsR))]
  have hpoly (B : ℝ) : cubic d B ≤ 1 := by
    unfold cubic
    have h₂ : 0 ≤ B^2/(8*d) := by positivity
    have h₄ : 0 ≤ 15*B^4/(128*(d*(d+2))) := by positivity
    have h₆ : 0 ≤ 315*B^6/(1024*(d*(d+2)*(d+4))) := by positivity
    linarith
  change Real.sqrt (r^2+s^2) * cubic d _ ≤ 2*R
  calc
    _ ≤ Real.sqrt (r^2+s^2) * 1 := mul_le_mul_of_nonneg_left (hpoly _) (Real.sqrt_nonneg _)
    _ ≤ 2*R := by simpa only [mul_one] using hSR

/-- Keep the true squared-distance moment and approximate only the squared mean.
The one-sided variance remainder holds for the actual iid solid-shell laws. -/
theorem shell_variance_cubic_error {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 < u) :
    let d : ℝ := (n:ℝ)+1
    let R := radius n (u+1)
    let μ := volumeShellMeasure (Space n) u (u+1)
    let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
    let A := (∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ) - P^2
    0 ≤ pairDistanceVariance μ - A ∧
      pairDistanceVariance μ - A ≤ 210 * R^2 / (d*(d+2)*(d+4)*(d+6)) := by
  dsimp only
  let d : ℝ := (n:ℝ)+1
  let R := radius n (u+1)
  let μ := volumeShellMeasure (Space n) u (u+1)
  let P := ∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)
  let M := innerSpaceMean μ μ
  let K := 2*R*(105/(4*(d*(d+2)*(d+4)*(d+6))))
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨h₀,h₁⟩ : 0 ≤ P-M ∧ P-M ≤ K := shell_mean_cubic_error hn hu
  have hle : u ≤ u+1 := by linarith
  have hC (c : ℝ) : (∫ _ in u..u+1, c) = c := by
    rw [intervalIntegral.integral_const]
    simp
  have hcont := continuous_shellApprox hu n
  have hfun (v : ℝ) : Continuous (fun t : ℝ => shellApprox n u (v,t)) :=
    hcont.comp (by fun_prop : Continuous (fun t : ℝ => (v,t)))
  have hP : P ≤ 2*R := by
    change (∫ v in u..u+1, ∫ w in u..u+1, shellApprox n u (v,w)) ≤ 2*R
    rw [← hC (2*R)]
    exact intervalIntegral.integral_mono_on hle
      ((continuous_unitWindow_kernel _ hcont u).intervalIntegrable _ _) intervalIntegrable_const
      (fun v hv => by
        rw [← hC (2*R)]
        exact intervalIntegral.integral_mono_on hle ((hfun v).intervalIntegrable _ _)
          intervalIntegrable_const (fun w hw => shellApprox_point_le hu hv hw))
  have hsum : 0 ≤ P+M := by linarith
  have hsumR : P+M ≤ 4*R := by linarith
  have hEq : pairDistanceVariance μ -
      ((∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ) - P^2) = (P-M)*(P+M) := by
    unfold pairDistanceVariance M
    ring
  change 0 ≤ pairDistanceVariance μ -
    ((∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ) - P^2) ∧
    pairDistanceVariance μ - ((∫ p : Space n × Space n, ‖p.1-p.2‖^2 ∂μ.prod μ) - P^2)
      ≤ 210*R^2/(d*(d+2)*(d+4)*(d+6))
  rw [hEq]
  refine ⟨mul_nonneg h₀ hsum, ?_⟩
  calc
    _ ≤ K*(4*R) := mul_le_mul h₁ hsumR hsum (h₀.trans h₁)
    _ = _ := by
      have hd : 0 < d := by dsimp [d]; positivity
      dsimp [K]
      field_simp
      ring

#print axioms shell_variance_cubic_error
end VarianceRadialError
