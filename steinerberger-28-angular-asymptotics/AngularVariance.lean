import Mathlib

namespace VarianceAngularAsymptotics

private theorem sqrt_one_sub_lower {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) :
    1-y/2-y^2/2 ≤ Real.sqrt (1-y) := by
  have hp : 0 ≤ 1-y/2-y^2/2 := by
    have he : 1-y/2-y^2/2 = (1-y)*(1+y/2) := by ring
    rw [he]
    exact mul_nonneg (by linarith) (by positivity)
  have hg : 0 ≤ y^2*(1-y)*(3+y)/4 :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)) (by norm_num)
  apply (sq_le_sq₀ hp (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by linarith)]
  nlinarith only [hg]

private theorem sqrt_one_sub_upper {y : ℝ} (_h₀ : 0 ≤ y) (h₁ : y ≤ 1) :
    Real.sqrt (1-y) ≤ 1-y/2 := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
  rw [Real.sq_sqrt (by linarith)]
  nlinarith only [sq_nonneg y]

noncomputable def symSqrt (x : ℝ) : ℝ :=
  (Real.sqrt (1+x)+Real.sqrt (1-x))/2

theorem symSqrt_nonneg (x : ℝ) : 0 ≤ symSqrt x := by
  unfold symSqrt
  positivity

theorem symSqrt_sq {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 1) :
    symSqrt x ^ 2 = (1+Real.sqrt (1-x^2))/2 := by
  have ha : 0 ≤ 1+x := by linarith
  have hb : 0 ≤ 1-x := by linarith
  have he : Real.sqrt (1+x)*Real.sqrt (1-x)=Real.sqrt (1-x^2) := by
    rw [← Real.sqrt_mul ha]
    congr 1
    ring
  unfold symSqrt
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, he]

theorem symSqrt_bounds {x : ℝ} (h₀ : -1 ≤ x) (h₁ : x ≤ 1) :
    1-x^2/8-x^4/4 ≤ symSqrt x ∧ symSqrt x ≤ 1-x^2/8 := by
  let y := x^2
  have hy : 0 ≤ y := sq_nonneg x
  have hy₁ : y ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)
    dsimp [y]
    nlinarith only [h]
  have hy₂ : y^2 ≤ y := by nlinarith only [mul_nonneg hy (sub_nonneg.mpr hy₁)]
  have hsq : symSqrt x ^ 2 = (1+Real.sqrt (1-y))/2 := symSqrt_sq h₀ h₁
  constructor
  · let z := y/4+y^2/4
    have hz : 0 ≤ z := by unfold z; positivity
    have hz' : z ≤ y/2 := by unfold z; linarith
    have hz₁ : z ≤ 1 := by linarith
    have hzl : Real.sqrt (1-z) ≤ symSqrt x := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (symSqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith), hsq]
      have h := sqrt_one_sub_lower hy hy₁
      unfold z
      linarith
    have hzsq : z^2 ≤ y^2/4 := by
      nlinarith only [pow_le_pow_left₀ hz hz' (2 : ℕ)]
    have hh := sqrt_one_sub_lower hz hz₁
    rw [show x^4 = y^2 by dsimp [y]; ring]
    change 1-y/8-y^2/4 ≤ symSqrt x
    dsimp [z] at *
    linarith
  · have hb : 0 ≤ 1-x^2/8 := by change 0 ≤ 1-y/8; linarith
    apply (sq_le_sq₀ (symSqrt_nonneg _) hb).mp
    rw [hsq]
    have h := sqrt_one_sub_upper hy hy₁
    change (1+Real.sqrt (1-y))/2 ≤ (1-y/8)^2
    nlinarith only [h, sq_nonneg y]

theorem normalized_conditional_variance_lower {d S B m : ℝ}
    (hd : 1 ≤ d) (hS : 0 ≤ S) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1)
    (hm₀ : 0 ≤ m) (hm : m ≤ 1-B^2/(8*d)) :
    S * (B^2/(4*d)) * (1-1/(16*d)) ≤ S * (1-m^2) := by
  have hd₀ : 0 < d := by linarith
  have hB₂ : B^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hB₁) (show 0 ≤ 1+B by linarith)]
  have h2 := pow_le_pow_left₀ hm₀ hm (2 : ℕ)
  have h3 : 1-B^2/(16*d) ≥ 1-1/(16*d) := by
    have h := div_le_div_of_nonneg_right hB₂ (by positivity : 0 ≤ 16*d)
    linarith
  have h4 : B^2/(4*d)*(1-1/(16*d)) ≤
      B^2/(4*d)*(1-B^2/(16*d)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : B^2/(4*d)*(1-B^2/(16*d)) = 1-(1-B^2/(8*d))^2 := by
    field_simp
    ring
  rw [h5] at h4
  have h6 : B^2/(4*d)*(1-1/(16*d)) ≤ 1-m^2 := by linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h6 hS

#print axioms symSqrt_bounds
#print axioms normalized_conditional_variance_lower
end VarianceAngularAsymptotics

open MeasureTheory
open scoped ENNReal

namespace VarianceAngularAsymptotics

theorem angular_mean_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hd : 0 < d) (hB : |B| ≤ 1)
    (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (h₂ : ∫ x, x^2 ∂μ = 1/d) :
    (∫ x, symSqrt (B*x) ∂μ) ≤ 1-B^2/(8*d) := by
  have hbx : ∀ᵐ x ∂μ, |B*x| ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have hup : ∀ᵐ x ∂μ, symSqrt (B*x) ≤ 1-(B*x)^2/8 := by
    filter_upwards [hbx] with x hx
    exact (symSqrt_bounds (abs_le.mp hx).1 (abs_le.mp hx).2).2
  have hcont : Continuous (fun x : ℝ => symSqrt (B*x)) := by
    unfold symSqrt
    fun_prop
  have hi : Integrable (fun x : ℝ => symSqrt (B*x)) μ := by
    apply (integrable_const (1:ℝ)).mono' hcont.aestronglyMeasurable
    filter_upwards [hup] with x hx
    rw [Real.norm_of_nonneg (symSqrt_nonneg _)]
    linarith [sq_nonneg (B*x)]
  have hi₂ : Integrable (fun x : ℝ => x^2) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx (2:ℕ)
    simpa [sq_abs] using hh
  have hj : Integrable (fun x : ℝ => 1-(B^2/8)*x^2) μ :=
    (integrable_const (1:ℝ)).sub (hi₂.const_mul _)
  have he (x : ℝ) : 1-(B*x)^2/8 = 1-(B^2/8)*x^2 := by ring
  simp only [he] at hup
  have h := integral_mono_ae hi hj hup
  rw [integral_sub (integrable_const (1:ℝ)) (hi₂.const_mul _), integral_const_mul, h₂] at h
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have heq : (B^2/8)*(1/d) = B^2/(8*d) := by field_simp [hd.ne']
  simpa only [integral_const, hμ, one_smul, heq] using h

#print axioms angular_mean_upper
end VarianceAngularAsymptotics


namespace VarianceAngularAsymptotics

theorem angular_fourth_remainder_of_pointwise (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B c : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (ht : ∀ x : ℝ, |x| ≤ 1 →
      |symSqrt x - (1-x^2/8-5*x^4/128)| ≤ c * |x|^6) :
    |(∫ x, symSqrt (B*x) ∂μ) -
      (1-(B^2/8)*(∫ x, x^2 ∂μ)-(5*B^4/128)*(∫ x, x^4 ∂μ))| ≤
      (c*B^6)*(∫ x, x^6 ∂μ) := by
  have hbx : ∀ᵐ x ∂μ, |B*x| ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have hi : Integrable (fun x : ℝ => symSqrt (B*x)) μ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold symSqrt; fun_prop)
    filter_upwards [hbx] with x hx
    rw [Real.norm_of_nonneg (symSqrt_nonneg _)]
    have hu := (symSqrt_bounds (abs_le.mp hx).1 (abs_le.mp hx).2).2
    linarith [sq_nonneg (B*x)]
  have hp (n : ℕ) : Integrable (fun x : ℝ => x^n) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs] with x hx
    simpa [Real.norm_eq_abs, abs_pow] using
      pow_le_pow_left₀ (abs_nonneg x) hx n
  let p := fun x : ℝ => 1-(B^2/8)*x^2-(5*B^4/128)*x^4
  have hip : Integrable p μ :=
    ((integrable_const (1:ℝ)).sub ((hp 2).const_mul _)).sub ((hp 4).const_mul _)
  have hμ : μ.real Set.univ = 1 := by simp [Measure.real]
  have hipv : (∫ x, p x ∂μ) =
      1-(B^2/8)*(∫ x, x^2 ∂μ)-(5*B^4/128)*(∫ x, x^4 ∂μ) := by
    dsimp [p]
    have ha : Integrable (fun x : ℝ => 1-(B^2/8)*x^2) μ :=
      (integrable_const (1:ℝ)).sub ((hp 2).const_mul _)
    rw [integral_sub ha ((hp 4).const_mul (5*B^4/128))]
    rw [integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => (B^2/8)*x^2)
      (integrable_const (1:ℝ)) ((hp 2).const_mul _)]
    simp only [integral_const, hμ, one_smul, integral_const_mul]
  rw [← hipv, ← integral_sub hi hip]
  calc
    |∫ x, symSqrt (B*x) - p x ∂μ| ≤ ∫ x, |symSqrt (B*x) - p x| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, (c*B^6)*x^6 ∂μ := by
      refine integral_mono_ae (by simpa [Real.norm_eq_abs] using (hi.sub hip).norm)
        ((hp 6).const_mul _) ?_
      filter_upwards [hbx] with x hx
      have he : 1-(B*x)^2/8-5*(B*x)^4/128 = p x := by dsimp [p]; ring
      have hh := ht (B*x) hx
      rw [he, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (B*x)^6)] at hh
      have he6 : c * (B*x)^6 = (c*B^6)*x^6 := by ring
      rwa [he6] at hh
    _ = _ := integral_const_mul _ _

theorem angular_spherical_moments_of_pointwise (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B c d : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (ht : ∀ x : ℝ, |x| ≤ 1 →
      |symSqrt x - (1-x^2/8-5*x^4/128)| ≤ c * |x|^6)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4))) :
    |(∫ x, symSqrt (B*x) ∂μ) -
      (1-B^2/(8*d)-15*B^4/(128*(d*(d+2))))| ≤
      (15*c*B^6)/(d*(d+2)*(d+4)) := by
  have h := angular_fourth_remainder_of_pointwise μ hB hs ht
  rw [h₂, h₄, h₆] at h
  have e₂ : (B^2/8)*(1/d) = B^2/(8*d) := by ring
  have e₄ : (5*B^4/128)*(3/(d*(d+2))) = 15*B^4/(128*(d*(d+2))) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have e₆ : (c*B^6)*(15/(d*(d+2)*(d+4))) = (15*c*B^6)/(d*(d+2)*(d+4)) := by ring
  simpa only [e₂, e₄, e₆] using h

#print axioms angular_spherical_moments_of_pointwise
#print axioms angular_fourth_remainder_of_pointwise
end VarianceAngularAsymptotics


set_option warningAsError true

namespace Stein28Remainder

theorem sqrt_quartic_remainder (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ 1 - y / 2 - y^2 / 8 - Real.sqrt (1-y) ∧
    1 - y / 2 - y^2 / 8 - Real.sqrt (1-y) ≤ y^3 / 2 := by
  let q := 1 - Real.sqrt (1-y)
  have hsq := Real.sq_sqrt (show 0 ≤ 1-y by linarith)
  have hs0 := Real.sqrt_nonneg (1-y)
  have hs1 : Real.sqrt (1-y) ≤ 1 := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hyq : y = q * (2-q) := by dsimp [q]; nlinarith
  have hqy : q ≤ y := by rw [hyq]; nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
  have hident : 1-y/2-y^2/8-Real.sqrt (1-y) = q^3*(4-q)/8 := by
    have hs : Real.sqrt (1-y) = 1-q := by dsimp [q]; ring
    rw [hs, hyq]
    ring
  rw [hident]
  constructor
  · have : 0 ≤ 4 - q := by linarith
    positivity
  · calc
      q^3 * (4-q) / 8 ≤ y^3 * 4 / 8 := by
        gcongr <;> linarith
      _ = y^3 / 2 := by ring


theorem symmetric_sqrt_sixth_remainder (x : ℝ) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    let h := (Real.sqrt (1+x) + Real.sqrt (1-x))/2
    0 ≤ 1-x^2/8-5*x^4/128-h ∧
    1-x^2/8-5*x^4/128-h ≤ (27/128 : ℝ)*x^6 := by
  dsimp only
  have hx1 : 0 ≤ 1+x := by linarith
  have hx2 : 0 ≤ 1-x := by linarith
  let y := x^2
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by dsimp [y]; nlinarith [mul_nonneg hx1 hx2]
  let q := 1-Real.sqrt (1-y)
  let z := q/2
  have hs0 := Real.sqrt_nonneg (1-y)
  have hs1 := Real.sq_sqrt (sub_nonneg.mpr hy1)
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hyq : y = q*(2-q) := by dsimp [q]; nlinarith
  have hqy : q ≤ y := by rw [hyq]; nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hzy : z ≤ y/2 := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by linarith
  have hdiff : z-y/4 = q^2/4 := by rw [hyq]; dsimp [z]; ring
  have hdiff0 : 0 ≤ z-y/4 := by rw [hdiff]; positivity
  have hdiff1 : z-y/4 ≤ y^2/4 := by rw [hdiff]; gcongr
  have hsum0 : 0 ≤ z+y/4 := by positivity
  have hsum1 : z+y/4 ≤ 3*y/4 := by linarith
  have hd0 : 0 ≤ z^2-(y/4)^2 := by
    nlinarith [mul_nonneg hdiff0 hsum0]
  have hd1 : z^2-(y/4)^2 ≤ 3*y^3/16 := by
    calc
      z^2-(y/4)^2 = (z-y/4)*(z+y/4) := by ring
      _ ≤ (y^2/4)*(3*y/4) := by gcongr
      _ = 3*y^3/16 := by ring
  have hz3 : z^3 ≤ y^3/8 := by
    calc
      z^3 ≤ (y/2)^3 := by gcongr
      _ = y^3/8 := by ring
  have hprod : Real.sqrt (1+x) * Real.sqrt (1-x) = Real.sqrt (1-y) := by
    rw [← Real.sqrt_mul hx1]
    congr 1
    dsimp [y]
    ring
  have hA := Real.sq_sqrt hx1
  have hB := Real.sq_sqrt hx2
  let h := (Real.sqrt (1+x) + Real.sqrt (1-x))/2
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hh2 : h^2 = 1-z := by
    dsimp [h, z, q]
    nlinarith [hprod]
  have hh : h = Real.sqrt (1-z) := by
    rw [← hh2, Real.sqrt_sq hh0]
  have hRy := sqrt_quartic_remainder y hy0 hy1
  have hRz := sqrt_quartic_remainder z hz0 hz1
  have hid :
      1-y/8-5*y^2/128-h =
        (1-y/2-y^2/8-Real.sqrt (1-y))/4 + (z^2-(y/4)^2)/8 +
        (1-z/2-z^2/8-Real.sqrt (1-z)) := by
    rw [hh]
    dsimp [z, q]
    ring
  change 0 ≤ 1-x^2/8-5*x^4/128-h ∧
    1-x^2/8-5*x^4/128-h ≤ (27/128 : ℝ)*x^6
  have hy' : y^2 = x^4 := by dsimp [y]; ring
  have hy'' : y^3 = x^6 := by dsimp [y]; ring
  rw [← hy', ← hy'']
  change 0 ≤ 1-y/8-5*y^2/128-h ∧
    1-y/8-5*y^2/128-h ≤ (27/128 : ℝ)*y^3
  rw [hid]
  constructor <;> linarith [hRy.1, hRy.2, hRz.1, hRz.2]

#print axioms symmetric_sqrt_sixth_remainder

end Stein28Remainder



namespace VarianceAngularAsymptotics

theorem angular_spherical_moments_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4))) :
    |(∫ x, symSqrt (B*x) ∂μ) -
      (1-B^2/(8*d)-15*B^4/(128*(d*(d+2))))| ≤
      (15*(27/128)*B^6)/(d*(d+2)*(d+4)) := by
  apply angular_spherical_moments_of_pointwise μ hB hs _ h₂ h₄ h₆
  intro x hx
  have hh := Stein28Remainder.symmetric_sqrt_sixth_remainder x (abs_le.mp hx).1 (abs_le.mp hx).2
  change 0 ≤ 1-x^2/8-5*x^4/128-symSqrt x ∧
    1-x^2/8-5*x^4/128-symSqrt x ≤ (27/128 : ℝ)*x^6 at hh
  rw [abs_sub_comm, abs_of_nonneg hh.1, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x^6)]
  exact hh.2

#print axioms angular_spherical_moments_remainder
end VarianceAngularAsymptotics


namespace VarianceAngularAsymptotics

theorem angular_mean_eq_symSqrt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ) :
    (∫ x, Real.sqrt (1-B*x) ∂μ) = ∫ x, symSqrt (B*x) ∂μ := by
  have hbx : ∀ᵐ x ∂μ, |B*x| ≤ 1 := by
    filter_upwards [hs] with x hx
    rw [abs_mul]
    exact mul_le_one₀ hB (abs_nonneg x) hx
  have i₁ : Integrable (fun x => Real.sqrt (1+B*x)) μ := by
    refine (integrable_const (Real.sqrt 2)).mono' (by fun_prop) ?_
    filter_upwards [hbx] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).2])
  have i₂ : Integrable (fun x => Real.sqrt (1-B*x)) μ := by
    refine (integrable_const (Real.sqrt 2)).mono' (by fun_prop) ?_
    filter_upwards [hbx] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hx).1])
  have he : (∫ x, Real.sqrt (1+B*x) ∂μ) = ∫ x, Real.sqrt (1-B*x) ∂μ := by
    have h := hn.integral_comp measurableEmbedding_neg (fun x => Real.sqrt (1-B*x))
    simpa only [mul_neg, sub_neg_eq_add] using h
  unfold symSqrt
  rw [integral_div, integral_add i₁ i₂, he]
  ring

theorem angular_distance_factor_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4))) :
    |(∫ x, Real.sqrt (1-B*x) ∂μ) -
      (1-B^2/(8*d)-15*B^4/(128*(d*(d+2))))| ≤
      (15*(27/128)*B^6)/(d*(d+2)*(d+4)) := by
  rw [angular_mean_eq_symSqrt μ hB hs hn]
  exact angular_spherical_moments_remainder μ hB hs h₂ h₄ h₆

#print axioms angular_mean_eq_symSqrt
#print axioms angular_distance_factor_remainder
end VarianceAngularAsymptotics

namespace VarianceAngularAsymptotics

-- t is the reciprocal dimension; u is the square of the angular parameter.
theorem angular_conditional_variance_square_transfer {t u m : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hm : |m - (1-u*t/8-15*u^2*t^2/128)| ≤ (7/2)*t^3) :
    |(1-m^2) - (u*t/4+7*u^2*t^2/32)| ≤ 8*t^3 := by
  let a := u*t/8
  let b := 15*u^2*t^2/128
  let p := 1-a-b
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  have ha : a ≤ t/8 := by
    unfold a
    linarith [mul_le_mul_of_nonneg_right hu1 ht0]
  have hu2 : u^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hu0 hu1 (2:ℕ)
  have hb : b ≤ t^2/8 := by
    unfold b
    nlinarith only [mul_le_mul_of_nonneg_right hu2 (sq_nonneg t), sq_nonneg t]
  have ht2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 (2:ℕ)
  have hp0 : 0 ≤ p := by unfold p; linarith
  have hp1 : p ≤ 1 := by unfold p; linarith
  have ht3 : 0 ≤ t^3 := by positivity
  have ht4 : t^4 ≤ t^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht1 ht3]
  have hmp : 0 ≤ m+p := by positivity
  have hmean2 : |m^2-p^2| ≤ 7*t^3 := calc
    _ = |m-p| * (m+p) := by
      rw [show m^2-p^2 = (m-p)*(m+p) by ring, abs_mul, abs_of_nonneg hmp]
    _ ≤ ((7/2)*t^3)*2 :=
      mul_le_mul hm (by linarith) hmp (by positivity)
    _ = _ := by ring
  have hab : a*b ≤ (t/8)*(t^2/8) :=
    mul_le_mul ha hb hb0 (by positivity)
  have hb2 : b^2 ≤ (t^2/8)^2 := pow_le_pow_left₀ hb0 hb (2:ℕ)
  have hrem : 2*a*b+b^2 ≤ t^3 := by
    nlinarith only [hab, hb2, ht4, ht3]
  have hrem0 : 0 ≤ 2*a*b+b^2 := by positivity
  have he : (1-p^2)-(u*t/4+7*u^2*t^2/32) = -(2*a*b+b^2) := by
    dsimp [p,a,b]
    ring
  calc
    _ = |-(m^2-p^2) + -(2*a*b+b^2)| := by
      rw [← he]
      congr 1
      ring
    _ ≤ |-(m^2-p^2)| + |-(2*a*b+b^2)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_neg, abs_of_nonneg hrem0]; linarith

#print axioms angular_conditional_variance_square_transfer
end VarianceAngularAsymptotics

namespace VarianceAngularAsymptotics

theorem angular_factor_conditional_variance_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {B d : ℝ} (hd : 1 ≤ d) (hB : |B| ≤ 1) (hs : ∀ᵐ x ∂μ, |x| ≤ 1)
    (hn : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (h₂ : ∫ x, x^2 ∂μ = 1/d)
    (h₄ : ∫ x, x^4 ∂μ = 3/(d*(d+2)))
    (h₆ : ∫ x, x^6 ∂μ = 15/(d*(d+2)*(d+4))) :
    let m := ∫ x, Real.sqrt (1-B*x) ∂μ
    |(1-m^2) - (B^2/(4*d)+7*B^4/(32*d^2))| ≤ 8/d^3 := by
  dsimp only
  let m := ∫ x, Real.sqrt (1-B*x) ∂μ
  let p := 1-B^2/(8*d)-15*B^4/(128*(d*(d+2)))
  let q := 1-B^2/(8*d)-15*B^4/(128*d^2)
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d+2 := by positivity
  have hd4 : 0 < d+4 := by positivity
  have hB2 : B^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg B) hB (2:ℕ)
  have hB4 : B^4 ≤ 1 := by
    have hab : |B|^4 ≤ 1^4 := pow_le_pow_left₀ (abs_nonneg B) hB (4:ℕ)
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^4)] at hab
    simpa only [one_pow] using hab
  have hB6 : B^6 ≤ 1 := by
    have hab : |B|^6 ≤ 1^6 := pow_le_pow_left₀ (abs_nonneg B) hB (6:ℕ)
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ B^6)] at hab
    simpa only [one_pow] using hab
  have hden : d^3 ≤ d*(d+2)*(d+4) := by nlinarith only [sq_nonneg d, hd0]
  have hm0 : 0 ≤ m := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hm1 : m ≤ 1 := by
    dsimp [m]
    rw [angular_mean_eq_symSqrt μ hB hs hn]
    have hm := angular_mean_upper μ hd0 hB hs h₂
    exact hm.trans (sub_le_self _ (by positivity))
  have hmp : |m-p| ≤ (405/128 : ℝ)/d^3 := calc
    _ ≤ (15*(27/128)*B^6)/(d*(d+2)*(d+4)) :=
      angular_distance_factor_remainder μ hB hs hn h₂ h₄ h₆
    _ ≤ (405/128 : ℝ)/(d*(d+2)*(d+4)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hpqe : p-q = (30*B^4/128)/(d^2*(d+2)) := by
    dsimp [p,q]
    field_simp
    ring
  have hpq : |p-q| ≤ (30/128 : ℝ)/d^3 := calc
    _ = (30*B^4/128)/(d^2*(d+2)) := by rw [hpqe, abs_of_nonneg (by positivity)]
    _ ≤ (30/128 : ℝ)/(d^2*(d+2)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg d])
  have hmq : |m-q| ≤ (7/2)*(1/d)^3 := calc
    _ = |(m-p)+(p-q)| := by congr 1; ring
    _ ≤ |m-p|+|p-q| := abs_add_le _ _
    _ ≤ (405/128 : ℝ)/d^3+(30/128 : ℝ)/d^3 := add_le_add hmp hpq
    _ = (435/128 : ℝ)*(1/d)^3 := by rw [div_pow, one_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have heq : q = 1-B^2*(1/d)/8-15*(B^2)^2*(1/d)^2/128 := by dsimp [q]; ring
  rw [heq] at hmq
  have ht1 : (1:ℝ)/d ≤ 1 := (div_le_iff₀ hd0).2 (by simpa using hd)
  have h := angular_conditional_variance_square_transfer (by positivity : 0 ≤ 1/d)
    ht1 (sq_nonneg B) hB2 hm0 hm1 hmq
  have e₁ : B^2*(1/d)/4 = B^2/(4*d) := by ring
  have e₂ : 7*(B^2)^2*(1/d)^2/32 = 7*B^4/(32*d^2) := by ring
  have e₃ : (8:ℝ)*(1/d)^3 = 8/d^3 := by ring
  simpa only [e₁,e₂,e₃] using h

#print axioms angular_factor_conditional_variance_remainder
end VarianceAngularAsymptotics
