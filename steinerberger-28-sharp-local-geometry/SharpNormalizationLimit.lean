/- SPDX-License-Identifier: MIT -/
import SharpVolumeNormalizationScalar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology

namespace SharpVolumeNormalization

/-- The quadratic affine normalization error is negligible at order h^A
when volume and centroid changes are at most order h^(A-1), and the
raw radial moment defect is at most order h^A. -/
theorem normalizedDefect_scaled_error {A h C v g b e : ℝ}
    (hh : 0<h) (hC : 0≤C)
    (hv : |v| ≤ C*h^(A-1))
    (hb : |b| ≤ C*h^(A-1))
    (hg : |g| ≤ C*h^A)
    (he : |e| ≤ 8*v^2+16 * |v| * |g|+2*b^2) :
    |e/h^A| ≤ C^2*(10*h^(A-2)+16*h^(A-1)) := by
  have hp : 0<h^A := Real.rpow_pos_of_pos hh _
  have hp₁ : 0<h^(A-1:ℝ) := Real.rpow_pos_of_pos hh _
  have hv₂ : v^2 ≤ C^2*(h^(A-1:ℝ))^2 := by
    rw [← sq_abs v, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hb₂ : b^2 ≤ C^2*(h^(A-1:ℝ))^2 := by
    rw [← sq_abs b, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hvg : |v| * |g| ≤ C^2*h^(A-1:ℝ)*h^A := by
    calc
      _ ≤ (C*h^(A-1:ℝ))*(C*h^A) :=
        mul_le_mul hv hg (abs_nonneg _) (mul_nonneg hC hp₁.le)
      _ = _ := by ring
  have hE : |e| ≤ C^2*(10*(h^(A-1:ℝ))^2+16*h^(A-1:ℝ)*h^A) := by
    calc
      _ ≤ _ := he
      _ ≤ 8*(C^2*(h^(A-1:ℝ))^2)+16*(C^2*h^(A-1:ℝ)*h^A)+
           2*(C^2*(h^(A-1:ℝ))^2) := by
        have hmid : 16 * |v| * |g| ≤ 16*(C^2*h^(A-1:ℝ)*h^A) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hvg (by norm_num)
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hv₂ (by norm_num)) hmid)
          (mul_le_mul_of_nonneg_left hb₂ (by norm_num))
      _ = _ := by ring
  have hPow : (h^(A-1:ℝ))^2/h^A = h^(A-2:ℝ) := by
    rw [← Real.rpow_natCast (h^(A-1:ℝ)) 2, ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
    congr 1
    ring
  rw [abs_div,abs_of_pos hp]
  calc
    _ ≤ (C^2*(10*(h^(A-1:ℝ))^2+16*h^(A-1:ℝ)*h^A))/h^A :=
      div_le_div_of_nonneg_right hE hp.le
    _ = C^2*(10*((h^(A-1:ℝ))^2/h^A)+16*h^(A-1:ℝ)) := by
      field_simp [hp.ne']
    _ = _ := by rw [hPow]

/-- The actual asymptotic transfer in arbitrary filters: once the small-scale
raw defect has leading coefficient D, the quadratic normalization estimate
preserves it under the quantitative volume/centroid hypotheses. -/
theorem normalizedDefect_preserves_limit {ι : Type*} {l : Filter ι}
    {h v b g G : ι→ℝ} {A C D : ℝ} (hA : 2<A) (hC : 0≤C)
    (hh : Tendsto h l (𝓝 0))
    (hBounds : ∀ᶠ i in l, 0<h i ∧
      |v i| ≤ C*(h i)^(A-1) ∧ |b i| ≤ C*(h i)^(A-1) ∧
      |g i| ≤ C*(h i)^A ∧
      |G i-g i| ≤ 8*(v i)^2+16 * |v i| * |g i|+2*(b i)^2)
    (hRaw : Tendsto (fun i => g i/(h i)^A) l (𝓝 D)) :
    Tendsto (fun i => G i/(h i)^A) l (𝓝 D) := by
  have hbound : ∀ᶠ i in l,
      |(G i-g i)/(h i)^A| ≤ C^2*(10*(h i)^(A-2)+16*(h i)^(A-1)) := by
    filter_upwards [hBounds] with i hi
    exact normalizedDefect_scaled_error hi.1 hC hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
  have hp₂ : Tendsto (fun i => (h i)^(A-2:ℝ)) l (𝓝 0) :=
    hh.rpow_const_nhds_zero (by linarith)
  have hp₁ : Tendsto (fun i => (h i)^(A-1:ℝ)) l (𝓝 0) :=
    hh.rpow_const_nhds_zero (by linarith)
  have hT : Tendsto (fun i => C^2*(10*(h i)^(A-2)+16*(h i)^(A-1))) l (𝓝 0) := by
    simpa only [mul_zero,add_zero] using ((hp₂.const_mul 10).add (hp₁.const_mul 16)).const_mul (C^2)
  have hneg : Tendsto (fun i => -(C^2*(10*(h i)^(A-2)+16*(h i)^(A-1)))) l (𝓝 0) := by
    simpa using hT.neg
  have hE : Tendsto (fun i => (G i-g i)/(h i)^A) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hT
      (hbound.mono fun _ hi => (abs_le.mp hi).1)
      (hbound.mono fun _ hi => (abs_le.mp hi).2)
  have hsum := hRaw.add hE
  rw [add_zero] at hsum
  convert hsum using 1
  funext i
  rw [← add_div]
  congr 1
  ring

#print axioms normalizedDefect_scaled_error
#print axioms normalizedDefect_preserves_limit
end SharpVolumeNormalization
