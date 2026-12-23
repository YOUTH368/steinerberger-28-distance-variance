/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace ShellMeanThird

theorem exp_quartic_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x-(1+x+x^2/2+x^3/6+x^4/24)| ≤ 3*|x|^5 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 5
  have hc : Complex.exp (x:ℂ)-∑ m∈Finset.range 5,(x:ℂ)^m/m.factorial =
      ((Real.exp x-(1+x+x^2/2+x^3/6+x^4/24):ℝ):ℂ) := by
    push_cast
    norm_num [Finset.sum_range_succ,Nat.factorial,Complex.ofReal_exp]
  rw [hc,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  have he : Real.exp |x| ≤ 3 := by
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=|x|) (by simpa using hx))).2
    have hh2 : |x|^2 ≤ |x| := by nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
    linarith only [hh,hh2,hx]
  have h' := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) 5)
  exact h.trans (by linarith only [h'])

theorem cosh_quartic_error {y : ℝ} (hy : |y| ≤ 1) :
    |Real.cosh y-(1+y^2/2+y^4/24)| ≤ 3*|y|^5 := by
  have h := exp_quartic_error hy
  have h' := exp_quartic_error (by simpa only [abs_neg] using hy : |-y| ≤ 1)
  rw [abs_neg] at h'
  have he : Real.cosh y-(1+y^2/2+y^4/24)=
    (Real.exp y-(1+y+y^2/2+y^3/6+y^4/24)+
      (Real.exp (-y)-(1+(-y)+(-y)^2/2+(-y)^3/6+(-y)^4/24)))/2 := by
    rw [Real.cosh_eq]
    ring
  rw [he,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith only [h,h'])

theorem sqrt_cosh_quartic_error {y : ℝ} (hy : |y| ≤ 1) :
    |Real.sqrt (Real.cosh y)-(1+y^2/4-y^4/96)| ≤ 4*|y|^5 := by
  let s := Real.sqrt (Real.cosh y)
  let P := 1+y^2/4-y^4/96
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=Real.cosh y := Real.sq_sqrt (Real.cosh_pos _).le
  have hy2 : y^2 ≤ 1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hy4 : y^4 ≤ y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have hP : 1 ≤ P := by dsimp [P]; linarith [sq_nonneg y]
  have hden : 1 ≤ s+P := by linarith
  have hden0 : 0 ≤ s+P := by linarith
  have hy6 : y^6 ≤ |y|^5 := by
    have h := pow_le_pow_of_le_one (abs_nonneg y) hy (show 5 ≤ 6 by decide)
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^6)] at h
    exact h
  have hy8 : y^8 ≤ |y|^5 := by
    have h := pow_le_pow_of_le_one (abs_nonneg y) hy (show 5 ≤ 8 by decide)
    rw [←abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^8)] at h
    exact h
  have he : (s-P)*(s+P)=Real.cosh y-(1+y^2/2+y^4/24)+(y^6/192-y^8/9216) := by
    rw [show (s-P)*(s+P)=s^2-P^2 by ring,hs2]
    unfold P
    ring
  have hrem : |y^6/192-y^8/9216| ≤ |y|^5 := by
    apply abs_le.mpr
    constructor <;> linarith only [hy6,hy8,show 0 ≤ y^6 by positivity,show 0 ≤ y^8 by positivity,
      pow_nonneg (abs_nonneg y) 5]
  have hh : |(s-P)*(s+P)| ≤ 4*|y|^5 := by
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [cosh_quartic_error hy,hrem])
  rw [abs_mul,abs_of_nonneg hden0] at hh
  exact (le_mul_of_one_le_right (abs_nonneg _) hden).trans hh

/-- A monomial of degree at least five is bounded by q⁵ whenever all
three variables are bounded in absolute value by q∈[0,1]. -/
theorem monomial5_bound {q t x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ht : |t| ≤ q) (hx : |x| ≤ q) (hy : |y| ≤ q) (i j k : ℕ) (hdeg : 5 ≤ i+j+k) :
    |t^i*x^j*y^k| ≤ q^5 := by
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow]
  have hi := pow_le_pow_left₀ (abs_nonneg t) ht i
  have hj := pow_le_pow_left₀ (abs_nonneg x) hx j
  have hk := pow_le_pow_left₀ (abs_nonneg y) hy k
  calc
    _  ≤  q^i*q^j*q^k :=
      mul_le_mul (mul_le_mul hi hj (pow_nonneg (abs_nonneg x) j) (pow_nonneg hq0 i))
        hk (pow_nonneg (abs_nonneg y) k) (by positivity)
    _ = q^(i+j+k) := by rw [pow_add,pow_add]
    _  ≤  q^5 := pow_le_pow_of_le_one hq0 hq1 hdeg

def radialPoly4 (x y : ℝ) : ℝ :=
  1+x+x^2/2+y^2/4+x^3/6+x*y^2/4+x^4/24+x^2*y^2/8-y^4/96

private theorem radial_poly4_truncation {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : |x| ≤ q) (hy : |y| ≤ q) :
    |(1+x+x^2/2+x^3/6+x^4/24)*(1+y^2/4-y^4/96)-radialPoly4 x y| ≤ q^5 := by
  have ht : |(0:ℝ)| ≤ q := by simpa using hq0
  have h0 := monomial5_bound hq0 hq1 ht hx hy 0 4 4 (by decide)
  have h1 := monomial5_bound hq0 hq1 ht hx hy 0 4 2 (by decide)
  have h2 := monomial5_bound hq0 hq1 ht hx hy 0 3 4 (by decide)
  have h3 := monomial5_bound hq0 hq1 ht hx hy 0 3 2 (by decide)
  have h4 := monomial5_bound hq0 hq1 ht hx hy 0 2 4 (by decide)
  have h5 := monomial5_bound hq0 hq1 ht hx hy 0 1 4 (by decide)
  rw [show (1+x+x^2/2+x^3/6+x^4/24)*(1+y^2/4-y^4/96)-radialPoly4 x y=
    -x^4*y^4/2304+x^4*y^2/96-x^3*y^4/576+x^3*y^2/24-x^2*y^4/192-x*y^4/96 by
      unfold radialPoly4; ring]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,pow_nonneg hq0 5]

theorem radial_quartic_error {q x y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx0 : x ≤ 0) (hx : |x| ≤ q) (hy : |y| ≤ q) :
    |Real.exp x*Real.sqrt (Real.cosh y)-radialPoly4 x y| ≤ 11*q^5 := by
  let P := 1+x+x^2/2+x^3/6+x^4/24
  let Q := 1+y^2/4-y^4/96
  have hE := exp_quartic_error (hx.trans hq1)
  have hS := sqrt_cosh_quartic_error (hy.trans hq1)
  have hexp : 0<Real.exp x := Real.exp_pos _
  have hE1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx0
  have hy2 : y^2 ≤ 1 := by rw [←sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg y) (hy.trans hq1) 2
  have hy4 : y^4 ≤ y^2 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy2)]
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith [sq_nonneg y]
  have hQ2 : Q ≤ 2 := by dsimp [Q]; linarith [show 0 ≤ y^4 by positivity]
  have hX5 := pow_le_pow_left₀ (abs_nonneg x) hx 5
  have hY5 := pow_le_pow_left₀ (abs_nonneg y) hy 5
  have heq : Real.exp x*Real.sqrt (Real.cosh y)-P*Q=
    Real.exp x*(Real.sqrt (Real.cosh y)-Q)+Q*(Real.exp x-P) := by ring
  have h1 : |Real.exp x*Real.sqrt (Real.cosh y)-P*Q| ≤ 10*q^5 := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hexp,abs_of_nonneg hQ]
    have hS' : Real.exp x*|Real.sqrt (Real.cosh y)-Q| ≤ 1*(4*|y|^5) :=
      mul_le_mul hE1 hS (abs_nonneg _) (by norm_num)
    have hE' : Q*|Real.exp x-P| ≤ 2*(3*|x|^5) :=
      mul_le_mul hQ2 hE (abs_nonneg _) (by norm_num)
    linarith only [hS',hE',hX5,hY5]
  have h2 : |P*Q-radialPoly4 x y| ≤ q^5 := radial_poly4_truncation hq0 hq1 hx hy
  have hh := abs_add_le (Real.exp x*Real.sqrt (Real.cosh y)-P*Q) (P*Q-radialPoly4 x y)
  rw [show Real.exp x*Real.sqrt (Real.cosh y)-P*Q+(P*Q-radialPoly4 x y)=
    Real.exp x*Real.sqrt (Real.cosh y)-radialPoly4 x y by ring] at hh
  linarith only [hh,h1,h2]

#print axioms exp_quartic_error
#print axioms sqrt_cosh_quartic_error
#print axioms monomial5_bound
#print axioms radial_quartic_error
end ShellMeanThird
