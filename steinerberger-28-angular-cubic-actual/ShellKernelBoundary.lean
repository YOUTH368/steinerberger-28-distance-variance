/- SPDX-License-Identifier: MIT -/
import ShellVarianceCubic

set_option warningAsError true
noncomputable section
open Filter
open scoped Topology

namespace VarianceRadialError

def rawRatio (p : ℝ × (ℝ × ℝ)) : ℝ :=
  2*p.2.1*p.2.2 / max (p.1^2) (p.2.1^2+p.2.2^2)

def rawCubicMean (d : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  Real.sqrt (p.2.1^2+p.2.2^2) * cubic d (rawRatio p)

theorem rawRatio_abs_le_one (p : ℝ × (ℝ × ℝ)) : |rawRatio p| ≤ 1 := by
  let D := max (p.1^2) (p.2.1^2+p.2.2^2)
  have hD : 0 ≤ D := (sq_nonneg p.1).trans (le_max_left _ _)
  by_cases h : D = 0
  · simp [rawRatio, ← show D = max (p.1^2) (p.2.1^2+p.2.2^2) by rfl, h]
  change |2*p.2.1*p.2.2/D| ≤ 1
  rw [abs_div, abs_of_nonneg hD, div_le_iff₀ (lt_of_le_of_ne hD (Ne.symm h)), one_mul]
  apply abs_le.mpr
  have hh : p.2.1^2+p.2.2^2 ≤ D := le_max_right _ _
  constructor <;> nlinarith [sq_nonneg (p.2.1+p.2.2), sq_nonneg (p.2.1-p.2.2)]

theorem abs_cubic_le {d B : ℝ} (hd : 0 < d) (hB : |B| ≤ 1) :
    |cubic d B| ≤ 1 + 1/(8*d) + 15/(128*(d*(d+2))) + 315/(1024*(d*(d+2)*(d+4))) := by
  have hb (k : ℕ) : |B|^k ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg B) hB k
  have hb₂ : B^2 ≤ 1 := by simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^2)] using hb 2
  have hb₄ : B^4 ≤ 1 := by simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^4)] using hb 4
  have hb₆ : B^6 ≤ 1 := by simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^6)] using hb 6
  have h₂ := div_le_div_of_nonneg_right hb₂ (by positivity : 0 ≤ 8*d)
  have h₄ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb₄ (by norm_num : (0:ℝ) ≤ 15))
    (by positivity : 0 ≤ 128*(d*(d+2)))
  have h₆ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb₆ (by norm_num : (0:ℝ) ≤ 315))
    (by positivity : 0 ≤ 1024*(d*(d+2)*(d+4)))
  have hpos₂ : 0 ≤ B^2/(8*d) := by positivity
  have hpos₄ : 0 ≤ 15*B^4/(128*(d*(d+2))) := by positivity
  have hpos₆ : 0 ≤ 315*B^6/(1024*(d*(d+2)*(d+4))) := by positivity
  rw [abs_le]
  unfold cubic
  constructor <;> linarith

theorem continuous_rawCubicMean {d : ℝ} (hd : 0 < d) : Continuous (rawCubicMean d) := by
  let S (p : ℝ × (ℝ × ℝ)) := p.2.1^2+p.2.2^2
  let D (p : ℝ × (ℝ × ℝ)) := max (p.1^2) (S p)
  have hS : Continuous S := by unfold S; fun_prop
  have hD : Continuous D := (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => p.1^2).max hS
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : D p = 0
  · have hSp : S p = 0 := le_antisymm
      ((le_max_right (p.1^2) (S p)).trans_eq hp) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hp0 : rawCubicMean d p = 0 := by change Real.sqrt (S p) * _ = _; rw [hSp, Real.sqrt_zero, zero_mul]
    change Tendsto (rawCubicMean d) (𝓝 p) (𝓝 (rawCubicMean d p))
    rw [hp0, tendsto_zero_iff_norm_tendsto_zero]
    let C := 1 + 1/(8*d) + 15/(128*(d*(d+2))) + 315/(1024*(d*(d+2)*(d+4)))
    have ht : Tendsto (fun q => Real.sqrt (S q)*C) (𝓝 p) (𝓝 0) := by
      have h := ((hS.sqrt).mul continuous_const : Continuous (fun q => Real.sqrt (S q)*C)).continuousAt (x := p)
      change Tendsto (fun q => Real.sqrt (S q)*C) (𝓝 p) (𝓝 (Real.sqrt (S p)*C)) at h
      simpa only [hSp, Real.sqrt_zero, zero_mul] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _)
    intro q
    change ‖rawCubicMean d q‖ ≤ Real.sqrt (S q)*C
    rw [Real.norm_eq_abs, rawCubicMean, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_cubic_le hd (rawRatio_abs_le_one q)) (Real.sqrt_nonneg _)
  · have hratio : ContinuousAt rawRatio p :=
      ContinuousAt.div₀ (by fun_prop : ContinuousAt (fun q : ℝ × (ℝ × ℝ) => 2*q.2.1*q.2.2) p)
        hD.continuousAt hp
    unfold rawCubicMean cubic
    exact hS.sqrt.continuousAt.mul
      (((continuousAt_const.sub ((hratio.pow 2).div_const _)).sub
        ((continuousAt_const.mul (hratio.pow 4)).div_const _)).sub
        ((continuousAt_const.mul (hratio.pow 6)).div_const _))

/-- Joint continuity in the cutoff and both radial volume coordinates,
including the degenerate point where the denominator and prefactor vanish. -/
theorem continuous_shellApprox_all (n : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => shellApprox n p.1 p.2) := by
  have hR : Continuous (radius n) := Real.continuous_rpow_const (by positivity)
  have hmap : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      (radius n p.1, radius n p.2.1, radius n p.2.2)) := by fun_prop
  exact (continuous_rawCubicMean (by positivity : 0 < (n:ℝ)+1)).comp hmap

#print axioms continuous_shellApprox_all
end VarianceRadialError
