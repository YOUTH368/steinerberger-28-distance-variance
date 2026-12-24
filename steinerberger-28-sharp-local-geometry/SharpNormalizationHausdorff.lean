/- SPDX-License-Identifier: MIT -/
import SharpVolumeNormalizationGeometricError
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Abel
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace SharpVolumeNormalization

/-- A small nonnegative power exponent has a Lipschitz inverse-volume
scaling factor on the interval |v|≤1/2. -/
theorem smallPower_linear {q v : ℝ} (hq₀ : 0≤q) (hq₁ : q≤1)
    (hv : |v|≤1/2) : |(1+v)^(-q)-1| ≤ 8 * |v| := by
  let F (x : ℝ) := (1+x)^(-q)
  let S := Icc (-|v|) |v|
  have hzero : (0:ℝ)∈S := by
    dsimp [S]; constructor <;> linarith [abs_nonneg v]
  have hvS : v∈S := ⟨neg_abs_le v, le_abs_self v⟩
  have hdiff (x : ℝ) (hx : x∈S) : DifferentiableAt ℝ F x :=
    (dilatedPower_hasDerivAt (q:=q) (by linarith [hx.1]) : HasDerivAt F _ x).differentiableAt
  have hbound (x : ℝ) (hx : x∈S) : ‖deriv F x‖ ≤ 8 := by
    have hxp : -1<x := by linarith [hx.1]
    have hpow := rpow_neg_bound_eight (x:=1+x) (p:=-q-1)
      (by linarith [hx.1]) (by linarith) (by linarith)
    have hp0 : 0≤(1+x)^(-q-1:ℝ) := Real.rpow_nonneg (by linarith) _
    rw [(dilatedPower_hasDerivAt (q:=q) hxp : HasDerivAt F _ x).deriv,
      Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hq₀,abs_of_nonneg hp0]
    calc
      _ ≤ 1*8 := mul_le_mul hq₁ hpow hp0 zero_le_one
      _ = _ := one_mul _
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) hzero hvS
  have hF0 : F 0=1 := by simp [F]
  rw [hF0,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at h
  exact h

theorem smallPower_le_two {q v : ℝ} (hq₀ : 0≤q) (hq₁ : q≤1)
    (hv : |v|≤1/2) : (1+v)^(-q:ℝ) ≤ 2 := by
  have hx : (1:ℝ)/2 ≤ 1+v := by linarith [(abs_le.mp hv).1]
  calc
    _ ≤ ((1:ℝ)/2)^(-q:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    _ ≤ ((1:ℝ)/2)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = 2 := by norm_num [Real.rpow_neg, Real.rpow_one]

#print axioms smallPower_linear
#print axioms smallPower_le_two
end SharpVolumeNormalization

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise matching under an affine inverse controls actual Hausdorff distance. -/
theorem affinePreimage_hausdorff_le (K : Set E) (a : E) {r R : ℝ}
    (hr : 0<r) (hR₀ : 0≤R) (hR : ∀ x∈K, ‖x‖≤R) :
    let L := (fun x : E => a+r • x) ⁻¹' K
    hausdorffDist L K ≤ |r⁻¹-1| * R + r⁻¹*‖a‖ := by
  dsimp only
  let f := fun x : E => a+r • x
  let g := fun y : E => r⁻¹ • (y-a)
  let L := f ⁻¹' K
  have hg (y : E) : f (g y)=y := by
    dsimp [f,g]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_comm a,sub_add_cancel]
  have hf (x : E) : g (f x)=x := by
    dsimp [g,f]
    rw [add_comm a,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hdist (y : E) (hy : y∈K) :
      dist (g y) y ≤ |r⁻¹-1| * R+r⁻¹*‖a‖ := by
    rw [dist_eq_norm]
    have he : g y-y = (r⁻¹-1) • y - r⁻¹ • a := by
      dsimp [g]
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖(r⁻¹-1) • y‖ + ‖r⁻¹ • a‖ := norm_sub_le _ _
      _ = |r⁻¹-1| * ‖y‖+r⁻¹*‖a‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hr.le)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hR y hy) (abs_nonneg _)) le_rfl
  change hausdorffDist L K ≤ _
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    have hfx : f x∈K := hx
    refine ⟨f x,hfx,?_⟩
    simpa only [hf] using hdist (f x) hfx
  · intro y hy
    have hgy : g y∈L := by change f (g y)∈K; rwa [hg]
    exact ⟨g y,hgy,by rw [dist_comm]; exact hdist y hy⟩

/-- The specific equal-volume affine normalization from the moment estimate
changes the actual set by Hausdorff distance at most linear mass and centroid errors. -/
theorem actual_haar_normalization_hausdorff_le
    (hd : 2 ≤ Module.finrank ℝ E)
    (K : Set E) (R : ℝ) (hR₀ : 0≤R) (hR : ∀ x∈K, ‖x‖≤R) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let V := (volume : Measure E).real B
    let v := (volume : Measure E).real K/V-1
    let a := ∫ x : E, x ∂normalizedVolume K
    let r := (1+v)^(1/d)
    let L := (fun x : E => a+r • x) ⁻¹' K
    |v|≤1/2 → hausdorffDist L K ≤ 8*R*|v|+2*‖a‖ := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let V := (volume : Measure E).real B
  let v := (volume : Measure E).real K/V-1
  let a := ∫ x : E, x ∂normalizedVolume K
  let r := (1+v)^(1/d)
  let L := (fun x : E => a+r • x) ⁻¹' K
  change |v|≤1/2 → hausdorffDist L K ≤ _
  intro hv
  have hd' : 2≤d := by
    change 2≤(Module.finrank ℝ E:ℝ)
    exact_mod_cast hd
  have hvp : 0<1+v := by linarith [(abs_le.mp hv).1]
  have hr : 0<r := Real.rpow_pos_of_pos hvp _
  have hq₀ : 0≤1/d := by positivity
  have hq₁ : 1/d≤1 := (div_le_one (by linarith : 0<d)).mpr (by linarith)
  have hri : r⁻¹ = (1+v)^(-(1/d):ℝ) := by
    unfold r
    rw [Real.rpow_neg hvp.le]
  have h₁ : |r⁻¹-1| ≤ 8 * |v| := by
    rw [hri]
    exact SharpVolumeNormalization.smallPower_linear hq₀ hq₁ hv
  have h₂ : r⁻¹≤2 := by
    rw [hri]
    exact SharpVolumeNormalization.smallPower_le_two hq₀ hq₁ hv
  have h := affinePreimage_hausdorff_le K a hr hR₀ hR
  change hausdorffDist L K ≤ _ at h
  calc
    _ ≤ _ := h
    _ ≤ (8 * |v|)*R+2*‖a‖ :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hR₀)
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    _ = _ := by ring

#print axioms affinePreimage_hausdorff_le
#print axioms actual_haar_normalization_hausdorff_le
end ConvexDistancePolar
