/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set

namespace SharpVolumeNormalization

theorem rpow_neg_bound_eight {x p : ℝ} (hx : (1:ℝ)/2 ≤ x)
    (hp₀ : -3 ≤ p) (hp₁ : p ≤ 0) : x ^ p ≤ 8 := by
  calc
    x ^ p ≤ ((1:ℝ)/2) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hx hp₁
    _ ≤ ((1:ℝ)/2) ^ (-3:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp₀
    _ = 8 := by norm_num [Real.rpow_neg, Real.rpow_natCast]

theorem dilatedPower_hasDerivAt {q v : ℝ} (hv : -1 < v) :
    HasDerivAt (fun x : ℝ => (1+x)^(-q)) (-q*(1+v)^(-q-1)) v := by
  have h := (Real.hasDerivAt_rpow_const (x:=1+v) (p:=-q)
    (Or.inl (by linarith))).comp v ((hasDerivAt_id' v).const_add (1:ℝ))
  simpa only [Function.comp_def, mul_one] using h

/-- For q=1+2/d and volume perturbation v, the unit-ball moment correction
has derivative proportional to v; the linear volume term cancels exactly. -/
theorem volumeMoment_hasDerivAt {q v : ℝ} (hq : q ≠ 0) (hv : -1 < v) :
    HasDerivAt (fun x : ℝ => (1+x)^(-q) * (q⁻¹+x)-q⁻¹)
      ((1-q)*v*(1+v)^(-q-1)) v := by
  have hp : 0 < 1+v := by linarith
  have h₁ := dilatedPower_hasDerivAt (q:=q) hv
  have h₂ : HasDerivAt (fun x : ℝ => q⁻¹+x) 1 v := (hasDerivAt_id' v).const_add q⁻¹
  have hpow : (1+v)^(-q:ℝ) = (1+v)^(-q-1:ℝ)*(1+v) := by
    calc
      _ = (1+v)^((-q-1)+(1:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
  have hEq : -q*(1+v)^(-q-1)*(q⁻¹+v)+(1+v)^(-q)*1 =
      (1-q)*v*(1+v)^(-q-1) := by
    rw [hpow]
    field_simp
    ring
  have h := (h₁.mul h₂).sub_const q⁻¹
  rw [hEq] at h
  exact h

theorem volumeMoment_deriv_zero {q : ℝ} (hq : q ≠ 0) :
    deriv (fun x : ℝ => (1+x)^(-q) * (q⁻¹+x)-q⁻¹) 0 = 0 := by
  simpa using (volumeMoment_hasDerivAt hq (v:=0) (by norm_num)).deriv

/-- Uniform quadratic estimate for the volume-only correction on |v|≤1/2. -/
theorem volumeMoment_quadratic {q v : ℝ} (hq₀ : 1 ≤ q) (hq₁ : q ≤ 2)
    (hv : |v| ≤ 1/2) :
    |(1+v)^(-q) * (q⁻¹+v)-q⁻¹| ≤ 8*v^2 := by
  let F (x : ℝ) := (1+x)^(-q)*(q⁻¹+x)-q⁻¹
  let S := Icc (-|v|) |v|
  have hzero : (0:ℝ) ∈ S := by
    dsimp [S]; constructor <;> linarith [abs_nonneg v]
  have hvS : v ∈ S := by
    exact ⟨neg_abs_le v, le_abs_self v⟩
  have hdiff (x : ℝ) (hx : x ∈ S) : DifferentiableAt ℝ F x :=
    (volumeMoment_hasDerivAt (by linarith : q ≠ 0) (by linarith [hx.1]) : HasDerivAt F _ x).differentiableAt
  have hbound (x : ℝ) (hx : x ∈ S) : ‖deriv F x‖ ≤ 8 * |v| := by
    have hxp : -1 < x := by linarith [hx.1]
    have hxabs : |x| ≤ |v| := abs_le.2 hx
    have hpow := rpow_neg_bound_eight (x:=1+x) (p:=-q-1) (by linarith [hx.1])
      (by linarith) (by linarith)
    have hp0 : 0 ≤ (1+x)^(-q-1:ℝ) := Real.rpow_nonneg (by linarith) _
    rw [(volumeMoment_hasDerivAt (by linarith : q ≠ 0) hxp : HasDerivAt F _ x).deriv,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonpos (by linarith : 1-q≤0)]
    have hA : -(1-q)*|x| ≤ |v| :=
      (mul_le_of_le_one_left (abs_nonneg x) (by linarith : -(1-q)≤1)).trans hxabs
    calc
      _ ≤ |v| * (1+x)^(-q-1:ℝ) := mul_le_mul_of_nonneg_right hA hp0
      _ ≤ |v| * 8 := mul_le_mul_of_nonneg_left hpow (abs_nonneg v)
      _ = _ := mul_comm ..
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _)
    hzero hvS
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0,sub_zero,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at h
  calc
    _ ≤ 8 * |v| * |v| := h
    _ = _ := by rw [mul_assoc, ← pow_two, sq_abs]

/-- Uniform linear estimate for the scaling factor near unit volume. -/
theorem dilatedPower_linear {q v : ℝ} (hq₀ : 1 ≤ q) (hq₁ : q ≤ 2)
    (hv : |v| ≤ 1/2) : |(1+v)^(-q)-1| ≤ 16 * |v| := by
  let F (x : ℝ) := (1+x)^(-q)
  let S := Icc (-|v|) |v|
  have hzero : (0:ℝ) ∈ S := by
    dsimp [S]; constructor <;> linarith [abs_nonneg v]
  have hvS : v ∈ S := ⟨neg_abs_le v, le_abs_self v⟩
  have hdiff (x : ℝ) (hx : x ∈ S) : DifferentiableAt ℝ F x :=
    (dilatedPower_hasDerivAt (q:=q) (by linarith [hx.1]) : HasDerivAt F _ x).differentiableAt
  have hbound (x : ℝ) (hx : x ∈ S) : ‖deriv F x‖ ≤ 16 := by
    have hxp : -1 < x := by linarith [hx.1]
    have hpow := rpow_neg_bound_eight (x:=1+x) (p:=-q-1) (by linarith [hx.1])
      (by linarith) (by linarith)
    have hp0 : 0 ≤ (1+x)^(-q-1:ℝ) := Real.rpow_nonneg (by linarith) _
    rw [(dilatedPower_hasDerivAt (q:=q) hxp : HasDerivAt F _ x).deriv,Real.norm_eq_abs,
      abs_mul,abs_neg,abs_of_nonneg (by linarith : 0≤q),abs_of_nonneg hp0]
    nlinarith [mul_le_mul hq₁ hpow hp0 (by norm_num : (0:ℝ)≤2)]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc _ _) hzero hvS
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs] at h
  exact h

/-- Scalar normalization error: quadratic in the relative volume error and centroid,
plus a linear scaling error times the raw moment defect. -/
theorem normalizedMoment_error {q v g b : ℝ} (hq₀ : 1≤q) (hq₁ : q≤2)
    (hv : |v|≤1/2) :
    |(1+v)^(-q)*(q⁻¹+v+g) - (1+v)^(1-q)*b^2 - q⁻¹ - g| ≤
      8*v^2 + 16 * |v| * |g| + 2*b^2 := by
  have hQ := volumeMoment_quadratic hq₀ hq₁ hv
  have hL := dilatedPower_linear hq₀ hq₁ hv
  have hv' := (abs_le.mp hv).1
  have hx : (1:ℝ)/2 ≤ 1+v := by linarith
  have hb : (1+v)^(1-q:ℝ) ≤ 2 := by
    calc
      (1+v)^(1-q:ℝ) ≤ ((1:ℝ)/2)^(1-q:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
      _ ≤ ((1:ℝ)/2)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 2 := by norm_num [Real.rpow_neg, Real.rpow_one]
  have hbp : 0 ≤ (1+v)^(1-q:ℝ) := Real.rpow_nonneg (by linarith) _
  let a := (1+v)^(-q)*(q⁻¹+v)-q⁻¹
  let c := ((1+v)^(-q)-1)*g
  let e := (1+v)^(1-q:ℝ)*b^2
  have hEq : (1+v)^(-q)*(q⁻¹+v+g)-(1+v)^(1-q:ℝ)*b^2-q⁻¹-g = a+c-e := by
    unfold a c e; ring
  have hC : |c| ≤ (16 * |v|) * |g| := by
    change |((1+v)^(-q)-1)*g| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg g)
  have hE : |e| ≤ 2*b^2 := by
    change |(1+v)^(1-q:ℝ)*b^2| ≤ _
    rw [abs_of_nonneg (mul_nonneg hbp (sq_nonneg b))]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg b)
  rw [hEq]
  calc
    _ ≤ |a+c| + |e| := abs_sub _ _
    _ ≤ (|a|+|c|)+|e| := add_le_add (abs_add_le a c) le_rfl
    _ ≤ 8*v^2+(16 * |v|) * |g|+2*b^2 :=
      add_le_add (add_le_add hQ hC) hE
    _ = _ := rfl

#print axioms volumeMoment_deriv_zero
#print axioms normalizedMoment_error
end SharpVolumeNormalization
