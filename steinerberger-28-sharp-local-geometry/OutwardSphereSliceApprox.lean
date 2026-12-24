/- SPDX-License-Identifier: MIT -/
import OutwardVerticalDefect
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped Interval

namespace OutwardVerticalDefect

def sphereScaledHeight (h u : ℝ) : ℝ := (Real.sqrt (1-h*u^2)-1)/h

/-- Actual sphere top root, uniform bound and exact first-order residual. -/
theorem sphere_scaled_height_data {h u : ℝ} (hh : 0<h) (hu : h*u^2≤1) :
    let b := sphereScaledHeight h u
    2*b+u^2+h*b^2=0 ∧ |b|≤u^2 ∧ |b+u^2/2|=h*b^2/2 := by
  dsimp only
  let b := sphereScaledHeight h u
  have hA : 0≤1-h*u^2 := by linarith
  have hs : (Real.sqrt (1-h*u^2))^2=1-h*u^2 := Real.sq_sqrt hA
  have hsb : h*b=Real.sqrt (1-h*u^2)-1 := by
    unfold b sphereScaledHeight
    field_simp
  have hbs : 1+h*b=Real.sqrt (1-h*u^2) := by linarith
  have hroot : 2*b+u^2+h*b^2=0 := by
    have he : (1+h*b)^2=1-h*u^2 := by rw [hbs,hs]
    have hz : h*(2*b+u^2+h*b^2)=0 := by nlinarith only [he]
    exact (mul_eq_zero.mp hz).resolve_left hh.ne'
  have hsqrtle : Real.sqrt (1-h*u^2)≤1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hh.le (sq_nonneg u)])
      _ = _ := Real.sqrt_one
  have hbnonpos : b≤0 := by
    apply nonpos_of_mul_nonpos_left (b:=h) _ hh
    linarith [hsb]
  have hfactor : 1≤2+h*b := by linarith [Real.sqrt_nonneg (1-h*u^2),hsb]
  have hprod : (-b)*(2+h*b)=u^2 := by nlinarith only [hroot]
  have hbnd : |b|≤u^2 := by
    rw [abs_of_nonpos hbnonpos,←hprod]
    exact le_mul_of_one_le_right (neg_nonneg.mpr hbnonpos) hfactor
  have hres : b+u^2/2= -(h*b^2/2) := by linarith [hroot]
  exact ⟨hroot,hbnd,by rw [hres,abs_neg,abs_of_nonneg (by positivity)]⟩

/-- Uniform scaled error O(h), explicit 6hM³, for the weighted radial
defect of the vertical segment between the actual sphere top and any
normalized top z bounded by M. -/
theorem scaled_sphere_slice_error {h u z M : ℝ} (hh : 0<h)
    (hsmall : h*M≤1/2) (hu : u^2≤M) (hz : |z|≤M) :
    let b := sphereScaledHeight h u
    |(∫ t in min b z..max b z, |2*t+u^2+h*t^2|)-(z+u^2/2)^2| ≤ 6*h*M^3 := by
  dsimp only
  let b := sphereScaledHeight h u
  have hM : 0≤M := (sq_nonneg u).trans hu
  have hu' : h*u^2≤1 := (mul_le_mul_of_nonneg_left hu hh.le).trans
    (hsmall.trans (by norm_num))
  obtain ⟨hroot,hbU,hres⟩ := sphere_scaled_height_data hh hu'
  have hb : |b|≤M := hbU.trans hu
  have hab : |z-b|≤2*M := by
    calc
      _ ≤ |z|+|b| := abs_sub _ _
      _ ≤ _ := by linarith
  have hab₂ : (z-b)^2≤(2*M)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [sq_abs] at h
  obtain ⟨hlo,hhi⟩ := scaled_slice_sandwich hh.le hsmall hb hz hroot
  let I := ∫ t in min b z..max b z, |2*t+u^2+h*t^2|
  have hI : |I-(z-b)^2|≤4*h*M^3 := by
    rw [abs_le]
    have hmul := mul_le_mul_of_nonneg_left hab₂ (mul_nonneg hh.le hM)
    change (1-h*M)*(z-b)^2≤I at hlo
    change I≤(1+h*M)*(z-b)^2 at hhi
    constructor <;> nlinarith only [hmul,hlo,hhi]
  have hb₂ : b^2≤M^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs] at hh
  have hres' : |b+u^2/2|≤h*M^2/2 := by
    rw [hres]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb₂ hh.le) (by norm_num)
  have hsum : |(z-b)+(z+u^2/2)|≤4*M := by
    have hz' : |z+u^2/2|≤2*M := by
      have hh := abs_add_le z (u^2/2)
      rw [abs_of_nonneg (by positivity : 0≤u^2/2)] at hh
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hdiff : |(z-b)^2-(z+u^2/2)^2|≤2*h*M^3 := by
    rw [show (z-b)^2-(z+u^2/2)^2 = -(b+u^2/2)*((z-b)+(z+u^2/2)) by ring, abs_mul, abs_neg]
    have hm := mul_le_mul hres' hsum (abs_nonneg _) (by positivity : 0≤h*M^2/2)
    nlinarith only [hm]
  change |I-(z+u^2/2)^2| ≤ _
  calc
    _ ≤ |I-(z-b)^2|+|(z-b)^2-(z+u^2/2)^2| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- Actual physical segment weighted defect, divided by h², differs from
the parabolic limiting square by at most the stated explicit error. -/
theorem physical_sphere_slice_error {h u z M : ℝ} (hh : 0<h)
    (hsmall : h*M≤1/2) (hu : u^2≤M) (hz : |z|≤M) :
    let s := Real.sqrt (1-h*u^2)
    |(∫ t in min s (1+h*z)..max s (1+h*z), |h*u^2+t^2-1|)/h^2 -
      (z+u^2/2)^2| ≤ 6*h*M^3 := by
  dsimp only
  have hEq : Real.sqrt (1-h*u^2)=1+h*sphereScaledHeight h u := by
    unfold sphereScaledHeight
    field_simp
    ring
  rw [hEq,physical_slice_eq_scaled hh]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne')]
  exact scaled_sphere_slice_error hh hsmall hu hz

end OutwardVerticalDefect
#print axioms OutwardVerticalDefect.sphere_scaled_height_data
#print axioms OutwardVerticalDefect.scaled_sphere_slice_error
#print axioms OutwardVerticalDefect.physical_sphere_slice_error
