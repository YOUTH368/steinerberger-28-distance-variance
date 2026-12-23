/- SPDX-License-Identifier: MIT -/
import ShellFourthAbstractPointwise
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Set ShellMeanThird
namespace ShellVarianceFourth

private theorem monomial_bound {q t x y : ℝ} (hq : 1≤q)
    (ht : |t|≤q) (hx : |x|≤q) (hy : |y|≤q)
    (i j k : ℕ) (hdeg : i+j+k≤4) : |t^i*x^j*y^k|≤q^4 := by
  have hq0 : 0≤q := by linarith
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  calc
    _ ≤ q^i*q^j*q^k := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht _) (pow_le_pow_left₀ (abs_nonneg x) hx _) (pow_nonneg (abs_nonneg x) _) (pow_nonneg hq0 _))
        (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_nonneg (abs_nonneg y) _) (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg hq0 _))
    _ = q^(i+j+k) := by rw [←pow_add,←pow_add]
    _ ≤ q^4 := pow_le_pow_right₀ hq hdeg

private theorem genericPoly4_growth {q t x y : ℝ} (hq : 1≤q)
    (ht : |t|≤q) (hx : |x|≤q) (hy : |y|≤q) : |genericPoly4 t x y|≤12*q^4 := by
  have h0 := monomial_bound hq ht hx hy 0 0 0 (by decide)
  have h1 := monomial_bound hq ht hx hy 0 1 0 (by decide)
  have h2 := monomial_bound hq ht hx hy 1 0 0 (by decide)
  have h3 := monomial_bound hq ht hx hy 0 2 0 (by decide)
  have h4 := monomial_bound hq ht hx hy 0 0 2 (by decide)
  have h5 := monomial_bound hq ht hx hy 2 0 0 (by decide)
  have h6 := monomial_bound hq ht hx hy 1 1 0 (by decide)
  have h7 := monomial_bound hq ht hx hy 0 3 0 (by decide)
  have h8 := monomial_bound hq ht hx hy 0 1 2 (by decide)
  have h9 := monomial_bound hq ht hx hy 3 0 0 (by decide)
  have h10 := monomial_bound hq ht hx hy 1 0 2 (by decide)
  have h11 := monomial_bound hq ht hx hy 2 1 0 (by decide)
  have h12 := monomial_bound hq ht hx hy 1 2 0 (by decide)
  have h13 := monomial_bound hq ht hx hy 0 4 0 (by decide)
  have h14 := monomial_bound hq ht hx hy 0 2 2 (by decide)
  have h15 := monomial_bound hq ht hx hy 0 0 4 (by decide)
  have h16 := monomial_bound hq ht hx hy 1 3 0 (by decide)
  have h17 := monomial_bound hq ht hx hy 1 1 2 (by decide)
  have h18 := monomial_bound hq ht hx hy 2 2 0 (by decide)
  have h19 := monomial_bound hq ht hx hy 2 0 2 (by decide)
  have h20 := monomial_bound hq ht hx hy 3 1 0 (by decide)
  have h21 := monomial_bound hq ht hx hy 4 0 0 (by decide)
  simp only [pow_zero,pow_one,mul_one,one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  unfold genericPoly4 kernelFourth
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h0).1,(abs_le.mp h0).2, (abs_le.mp h1).1,(abs_le.mp h1).2, (abs_le.mp h2).1,(abs_le.mp h2).2, (abs_le.mp h3).1,(abs_le.mp h3).2, (abs_le.mp h4).1,(abs_le.mp h4).2, (abs_le.mp h5).1,(abs_le.mp h5).2, (abs_le.mp h6).1,(abs_le.mp h6).2, (abs_le.mp h7).1,(abs_le.mp h7).2, (abs_le.mp h8).1,(abs_le.mp h8).2, (abs_le.mp h9).1,(abs_le.mp h9).2, (abs_le.mp h10).1,(abs_le.mp h10).2, (abs_le.mp h11).1,(abs_le.mp h11).2, (abs_le.mp h12).1,(abs_le.mp h12).2, (abs_le.mp h13).1,(abs_le.mp h13).2, (abs_le.mp h14).1,(abs_le.mp h14).2, (abs_le.mp h15).1,(abs_le.mp h15).2, (abs_le.mp h16).1,(abs_le.mp h16).2, (abs_le.mp h17).1,(abs_le.mp h17).2, (abs_le.mp h18).1,(abs_le.mp h18).2, (abs_le.mp h19).1,(abs_le.mp h19).2, (abs_le.mp h20).1,(abs_le.mp h20).2, (abs_le.mp h21).1,(abs_le.mp h21).2,show 0≤q^4 by positivity]

/-- Abstract normalized angular-radial kernel. -/
def abstractKernel (μ : Measure ℝ) (a b : ℝ) : ℝ :=
  Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)*
    (∫ c,Real.sqrt (1-sechGeneric (b-a)*c) ∂μ)

private theorem abstractKernel_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hs : ∀ᵐ c ∂μ, |c|≤1) : |abstractKernel μ a b|≤2 := by
  let F := Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)
  let C := sechGeneric (b-a)
  let f (c : ℝ) := Real.sqrt (1-C*c)
  have hF0 : 0≤F := by dsimp [F]; positivity
  have hF1 : F≤1 := by
    dsimp [F]
    rw [Real.sqrt_le_iff]
    have ha' := Real.exp_le_one_iff.mpr (show -(2*a)≤0 by linarith)
    have hb' := Real.exp_le_one_iff.mpr (show -(2*b)≤0 by linarith)
    constructor <;> linarith
  have hC0 : 0<C := by dsimp [C,sechGeneric]; positivity
  have hC1 : C≤1 := by
    dsimp [C,sechGeneric]
    exact (inv_le_one₀ (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  have hf : ∀ᵐ c ∂μ, ‖f c‖≤2 := by
    filter_upwards [hs] with c hc
    have hCabs : |C|≤1 := by rwa [abs_of_pos hC0]
    have hCc : |C*c|≤1 := by rw [abs_mul]; exact mul_le_one₀ hCabs (abs_nonneg _) hc
    have h := Real.sqrt_le_sqrt (show 1-C*c≤2 by linarith [(abs_le.mp hCc).1])
    have hs2 : Real.sqrt 2≤2 := by rw [Real.sqrt_le_iff]; norm_num
    rw [Real.norm_of_nonneg (show 0≤f c by dsimp [f]; positivity)]
    exact h.trans hs2
  have hf2 := norm_integral_le_of_norm_le_const hf
  have hm : |(∫ c,f c ∂μ)|≤2 := by simpa [Real.norm_eq_abs,Measure.real] using hf2
  change |F*(∫ c,f c ∂μ)|≤2
  rw [abs_mul,abs_of_nonneg hF0]
  simpa using mul_le_mul hF1 hm (abs_nonneg _) (by norm_num : (0:ℝ)≤1)

/-- Global pure abstract fourth Taylor kernel with fifth-power log envelope. -/
theorem abstract_kernel_fourth_global (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d B a b : ℝ} (hd : 0<d) (hd1 : 1≤d)
    (hB : 1≤B) (ha : 0≤a) (hb : 0≤b)
    (haB : a≤B*(1/d)) (hbB : b≤B*(1/d))
    (hs : ∀ᵐ x ∂μ, |x|≤1)
    (hn : MeasurePreserving (fun x : ℝ=>-x) μ μ)
    (h₂ : ∫ x,x^2 ∂μ=1/d)
    (h₄ : ∫ x,x^4 ∂μ=3/(d*(d+2)))
    (h₆ : ∫ x,x^6 ∂μ=15/(d*(d+2)*(d+4)))
    (h₈ : ∫ x,x^8 ∂μ=105/(d*(d+2)*(d+4)*(d+6)))
    (h₁₀ : ∫ x,x^10 ∂μ=945/(d*(d+2)*(d+4)*(d+6)*(d+8))) :
    let t := 1/d
    |abstractKernel μ a b-genericPoly4 t (-(a+b)/2) (b-a)|≤1160*B^5*t^5 := by
  dsimp only
  let t := 1/d
  let q := B*t
  have ht : 0≤t := by dsimp [t]; positivity
  by_cases hq : q≤1
  · have h := abstract_kernel_fourth_small μ hd hd1 hB ha hb haB hbB hq hs hn h₂ h₄ h₆ h₈ h₁₀
    change |abstractKernel μ a b-genericPoly4 t (-(a+b)/2) (b-a)|≤_ at h
    have hB45 : B^4≤B^5 := pow_le_pow_right₀ hB (by decide)
    have hB25 : B^2≤B^5 := pow_le_pow_right₀ hB (by decide)
    have hB05 : (1:ℝ)≤B^5 := by simpa using pow_le_pow_right₀ hB (show 0≤5 by decide)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hB45,hB25,hB05]) (pow_nonneg ht 5))
  · have hq1 : 1≤q := le_of_lt (lt_of_not_ge hq)
    have hx : |-(a+b)/2|≤q := by rw [abs_of_nonpos (by linarith)]; dsimp [q,t] at *; linarith
    have hy : |b-a|≤q := abs_le.mpr ⟨by dsimp [q,t] at *; linarith,by dsimp [q,t] at *; linarith⟩
    have htq : |t|≤q := by rw [abs_of_nonneg ht]; dsimp [q]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hB)]
    have hP := genericPoly4_growth hq1 htq hx hy
    have hA := abstractKernel_bound μ ha hb hs
    have hq45 : q^4≤q^5 := pow_le_pow_right₀ hq1 (by decide)
    have hq05 : (1:ℝ)≤q^5 := by simpa using pow_le_pow_right₀ hq1 (show 0≤5 by decide)
    calc
      _ ≤ 2+12*q^4 := (abs_sub _ _).trans (add_le_add hA hP)
      _ ≤ 1160*q^5 := by linarith only [hq45,hq05]
      _ = _ := by dsimp [q,t]; ring

#print axioms abstract_kernel_fourth_global
end ShellVarianceFourth
