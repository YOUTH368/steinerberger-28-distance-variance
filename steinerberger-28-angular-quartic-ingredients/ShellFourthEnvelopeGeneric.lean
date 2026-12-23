/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
namespace ShellVarianceFourth

private theorem monomial_fourth_growth {q t x y : ℝ} (hq : 0 ≤ q)
    (ht : |t| ≤ q) (hx : |x| ≤ q) (hy : |y| ≤ q)
    (i j k : ℕ) (hdeg : i+j+k=4) :
    |t^i*x^j*y^k| ≤ q^4 := by
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  calc
    _ ≤ q^i*q^j*q^k := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg t) ht _) (pow_le_pow_left₀ (abs_nonneg x) hx _) (pow_nonneg (abs_nonneg x) _) (pow_nonneg hq _))
        (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_nonneg (abs_nonneg y) _) (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))
    _ = _ := by rw [←pow_add,←pow_add,hdeg]

private theorem kernel_fourth_growth {q t x y : ℝ} (hq : 0 ≤ q)
    (ht : |t|≤q) (hx : |x|≤q) (hy : |y|≤q) :
    |kernelFourth t x y|≤2*q^4 := by
  have h0 := monomial_fourth_growth hq ht hx hy 0 4 0 (by decide)
  have h1 := monomial_fourth_growth hq ht hx hy 0 2 2 (by decide)
  have h2 := monomial_fourth_growth hq ht hx hy 0 0 4 (by decide)
  have h3 := monomial_fourth_growth hq ht hx hy 1 3 0 (by decide)
  have h4 := monomial_fourth_growth hq ht hx hy 1 1 2 (by decide)
  have h5 := monomial_fourth_growth hq ht hx hy 2 2 0 (by decide)
  have h6 := monomial_fourth_growth hq ht hx hy 2 0 2 (by decide)
  have h7 := monomial_fourth_growth hq ht hx hy 3 1 0 (by decide)
  have h8 := monomial_fourth_growth hq ht hx hy 4 0 0 (by decide)
  simp only [pow_zero,pow_one,mul_one,one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold kernelFourth
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,(abs_le.mp h6).1,(abs_le.mp h6).2,(abs_le.mp h7).1,(abs_le.mp h7).2,(abs_le.mp h8).1,(abs_le.mp h8).2,pow_nonneg hq 4]


/-- Global quartic envelope from a small-box fourth-order error and
a cubic global bound, both for the same function. -/
theorem global_fourth_envelope {t B a b A P : ℝ}
    (ht : 0≤t) (hB : 1≤B)
    (ha : 0≤a) (hb : 0≤b) (haB : a≤B*t) (hbB : b≤B*t)
    (hsmallErr : B*t≤1 →
      |A-(P+kernelFourth t (-(a+b)/2) (b-a))|≤
        (200*B^4+500*B^2+437+23*B^5)*t^5)
    (hthird : |A-P|≤243*B^6*t^4) :
    |A-(P+kernelFourth t (-(a+b)/2) (b-a))|≤1160*B^7*t^5 := by
  let q := B*t
  have hB0 : 0≤B := by linarith
  have hB47 : B^4≤B^7 := pow_le_pow_right₀ hB (by decide)
  have hB27 : B^2≤B^7 := pow_le_pow_right₀ hB (by decide)
  have hB57 : B^5≤B^7 := pow_le_pow_right₀ hB (by decide)
  have hB07 : (1:ℝ)≤B^7 := by simpa using pow_le_pow_right₀ hB (show 0≤7 by decide)
  have hq0 : 0≤q := by dsimp [q]; positivity
  by_cases hsmall : q≤1
  · exact (hsmallErr hsmall).trans (mul_le_mul_of_nonneg_right (by linarith only [hB47,hB27,hB57,hB07]) (pow_nonneg ht 5))
  · have hq : 1≤q := (lt_of_not_ge hsmall).le
    have hx : |-(a+b)/2|≤q := by rw [abs_of_nonpos (by linarith)]; dsimp [q] at *; linarith
    have hy : |b-a|≤q := abs_le.mpr ⟨by dsimp [q] at *; linarith,by dsimp [q] at *; linarith⟩
    have htq : |t|≤q := by rw [abs_of_nonneg ht]; dsimp [q]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hB)]
    have hk := kernel_fourth_growth hq0 htq hx hy
    have hk' : |kernelFourth t (-(a+b)/2) (b-a)|≤2*B^7*t^5 := by
      have hq45 : q^4≤q^5 := pow_le_pow_right₀ hq (by decide)
      calc
        _ ≤ 2*q^4 := hk
        _ ≤ 2*q^5 := by linarith only [hq45]
        _ = 2*B^5*t^5 := by dsimp [q]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hB57 (pow_nonneg ht 5)]
    have h3' := hthird.trans (show 243*B^6*t^4≤243*B^7*t^5 from by
      calc
        _ ≤ (243*B^6*t^4)*q := by
          nlinarith only [mul_le_mul_of_nonneg_left hq (show 0≤243*B^6*t^4 by positivity)]
        _ = _ := by dsimp [q]; ring)
    rw [show A-(P+kernelFourth t (-(a+b)/2) (b-a))=
      (A-P)-kernelFourth t (-(a+b)/2) (b-a) by ring]
    exact (abs_sub _ _).trans (by nlinarith only [h3',hk',show 0≤B^7*t^5 by positivity])

#print axioms global_fourth_envelope
end ShellVarianceFourth
