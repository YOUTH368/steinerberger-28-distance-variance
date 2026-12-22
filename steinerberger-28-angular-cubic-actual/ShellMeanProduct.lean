import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace ShellMeanTaylor

private theorem exp_upper (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 / 2 := by
  let f : ℝ → ℝ := fun x => 1-x+x^2/2-Real.exp (-x)
  have hd (y : ℝ) : HasDerivAt f (-1+y+Real.exp (-y)) y := by
    dsimp [f]
    convert (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div_const 2)).sub
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg) using 1 <;> first | rfl | simp
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hd y).deriv]
      linarith [Real.add_one_le_exp (-y)]
  have h := hm (by simp : (0:ℝ) ∈ Set.Ici 0) hx hx
  simpa [f] using h

private theorem exp_lower (x : ℝ) (hx : 0 ≤ x) :
    1 - x + x^2 / 2 - x^3 / 6 ≤ Real.exp (-x) := by
  let f : ℝ → ℝ := fun x => Real.exp (-x)-(1-x+x^2/2-x^3/6)
  have hd (y : ℝ) : HasDerivAt f (-Real.exp (-y)+1-y+y^2/2) y := by
    dsimp [f]
    convert ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg).sub
      ((((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div_const 2)).sub
      (((hasDerivAt_id y).pow 3).div_const 6)) using 1 <;> first | rfl | (simp; ring)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      have hy' : 0 ≤ y := by simpa using (interior_subset hy)
      nlinarith [exp_upper y hy']
  have h := hm (by simp : (0:ℝ) ∈ Set.Ici 0) hx hx
  simpa [f] using h

/-- The quadratic approximation to the square root on the entire unit interval
has a remainder of fixed sign and at most half of the cube. -/
theorem sqrt_remainder (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ 1-z/2-z^2/8-Real.sqrt (1-z) ∧
    1-z/2-z^2/8-Real.sqrt (1-z) ≤ z^3/2 := by
  let w := 1-Real.sqrt (1-z)
  have hs := Real.sq_sqrt (show 0 ≤ 1-z by linarith)
  have hn := Real.sqrt_nonneg (1-z)
  have h1 : Real.sqrt (1-z) ≤ 1 := by nlinarith
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have heq : z = 2*w-w^2 := by dsimp [w]; nlinarith
  have hwz : w ≤ z := by nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hw1)]
  have he : 1-z/2-z^2/8-Real.sqrt (1-z) = w^3*(4-w)/8 := by
    have h : Real.sqrt (1-z)=1-w := by dsimp [w]; ring
    rw [h, heq]
    ring
  rw [he]
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hw0 _) (by linarith)) (by norm_num)
  · have ha : w^3 * (4-w) ≤ w^3 * 4 := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hb := pow_le_pow_left₀ hw0 hwz 3
    linarith

/-- Uniform pointwise expansion of the zero-angle normalized shell kernel
in the two nonnegative scaled logarithmic radii. -/
theorem normalized_kernel_remainder (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2) -
      (1-(a+b)/2+(a^2+b^2)/2-(a+b)^2/8)| ≤ (2:ℝ)*(a+b)^3 := by
  let z := 1-(Real.exp (-(2*a))+Real.exp (-(2*b)))/2
  let s := a+b
  let q := a^2+b^2
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqs : q ≤ s^2 := by dsimp [q,s]; nlinarith [mul_nonneg ha hb]
  have ha1 : Real.exp (-(2*a)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hb1 : Real.exp (-(2*b)) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith [Real.exp_pos (-(2*a)),Real.exp_pos (-(2*b))]
  have hzs : z ≤ s := by
    dsimp [z,s]; linarith [Real.add_one_le_exp (-(2*a)),Real.add_one_le_exp (-(2*b))]
  have hsz : s-q ≤ z := by
    dsimp [z,s,q]
    nlinarith [exp_upper (2*a) (by positivity), exp_upper (2*b) (by positivity)]
  have h3 : z ≤ s-q+(2/3)*(a^3+b^3) := by
    dsimp [z,s,q]
    nlinarith [exp_lower (2*a) (by positivity), exp_lower (2*b) (by positivity)]
  have hab3 : a^3+b^3 ≤ s^3 := by
    dsimp [s]
    nlinarith [mul_nonneg ha (sq_nonneg b), mul_nonneg hb (sq_nonneg a)]
  have hzsq : z^2 ≤ s^2 := pow_le_pow_left₀ hz0 hzs 2
  have hdifference : s^2-z^2 ≤ 2*s^3 := by
    have h1 : (s-z)*(s+z) ≤ q*(s+z) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : q*(s+z) ≤ q*(2*s) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0
    have h3 := mul_le_mul_of_nonneg_right hqs (show 0 ≤ 2*s by positivity)
    nlinarith
  have hpow : z^3 ≤ s^3 := pow_le_pow_left₀ hz0 hzs 3
  have hroot := sqrt_remainder z hz0 hz1
  have harg : (Real.exp (-(2*a))+Real.exp (-(2*b)))/2=1-z := by dsimp [z]; ring
  rw [harg]
  change |Real.sqrt (1-z)-(1-s/2+q/2-s^2/8)| ≤ 2*s^3
  rw [abs_le]
  constructor <;> linarith [hroot.1,hroot.2]

#print axioms sqrt_remainder
#print axioms normalized_kernel_remainder

end ShellMeanTaylor


namespace ShellMeanAngular

noncomputable section

/-- Squared angular contrast, expressed with the squares of the two radii. -/
def contrast (a b : ℝ) : ℝ :=
  let x := Real.exp (-(2*a))
  let y := Real.exp (-(2*b))
  4*x*y/(x+y)^2

private theorem contrast_symm (a b : ℝ) : contrast a b = contrast b a := by
  simp only [contrast]
  rw [add_comm (Real.exp (-(2*a))) (Real.exp (-(2*b)))]
  ring

private theorem contrast_one_sub_le_aux (a b : ℝ) (hab : a ≤ b) :
    1-contrast a b ≤ 4*(b-a)^2 := by
  let w := Real.exp (-(2*(b-a)))
  have hwpos : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hwlower : 1-2*(b-a) ≤ w := by
    dsimp [w]
    linarith [Real.add_one_le_exp (-(2*(b-a)))]
  have hfac : Real.exp (-(2*b)) = Real.exp (-(2*a))*w := by
    dsimp [w]
    rw [← Real.exp_add]
    congr 1
    ring
  have hw2 : (1-w)^2 ≤ (2*(b-a))^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hw1) (by linarith) 2
  have he : 1-contrast a b = (1-w)^2/(1+w)^2 := by
    simp only [contrast]
    rw [hfac]
    have hx : Real.exp (-(2*a)) ≠ 0 := Real.exp_ne_zero _
    have hden : 1+w ≠ 0 := by positivity
    have hsum : Real.exp (-(2*a)) + Real.exp (-(2*a))*w ≠ 0 := by positivity
    field_simp
    ring
  rw [he]
  have hd : 0 < (1+w)^2 := by positivity
  apply (div_le_iff₀ hd).mpr
  have hdd : 1 ≤ (1+w)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hdd (show 0 ≤ 4*(b-a)^2 by positivity)
  nlinarith

theorem contrast_bounds (a b : ℝ) :
    0 ≤ contrast a b ∧ contrast a b ≤ 1 ∧
    1-contrast a b ≤ 4*(b-a)^2 := by
  have hx := Real.exp_pos (-(2*a))
  have hy := Real.exp_pos (-(2*b))
  refine ⟨?_, ?_, ?_⟩
  · unfold contrast
    positivity
  · unfold contrast
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (Real.exp (-(2*a))-Real.exp (-(2*b)))]
  · rcases le_total a b with h|h
    · exact contrast_one_sub_le_aux a b h
    · rw [contrast_symm]
      have h' := contrast_one_sub_le_aux b a h
      nlinarith

/-- Cubic angular multiplier at inverse dimension t, with squared contrast c. -/
def cubicFactor (t c : ℝ) : ℝ :=
  1-t*c/8-15*t^2*c^2/(128*(1+2*t))-315*t^3*c^3/(1024*(1+2*t)*(1+4*t))

theorem cubic_factor_remainder (t c : ℝ) (ht : 0 ≤ t) (_ht1 : t ≤ 1)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    |cubicFactor t c - (1-t/8-15*t^2/128)| ≤
      t*(1-c)/8 + 15*t^2*(1-c)/64 + t^3 := by
  have hd1 : 0 < 1+2*t := by positivity
  have hd2 : 0 < 1+4*t := by positivity
  have hc2 : c^2 ≤ 1 := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hc1)]
  have hc3 : c^3 ≤ 1 := by
    have h := pow_le_pow_left₀ hc hc1 3
    simpa using h
  have h1 : 0 ≤ t*(1-c)/8 := by positivity
  have h2 : 0 ≤ 15*t^2/128 - 15*t^2*c^2/(128*(1+2*t)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hc2 (show 0≤15*t^2 by positivity)
    nlinarith [pow_nonneg ht 3]
  have h3 : 15*t^2/128 - 15*t^2*c^2/(128*(1+2*t)) ≤
      15*t^2*(1-c)/64 + 15*t^3/64 := by
    rw [sub_le_iff_le_add]
    -- move one fraction to the other side with explicit subtraction
    have hd : 0 < 128*(1+2*t) := by positivity
    have he : 15*t^2/128 - (15*t^2*(1-c)/64 + 15*t^3/64) ≤
        15*t^2*c^2/(128*(1+2*t)) := by
      apply (le_div_iff₀ hd).mpr
      have hsq : 0 ≤ t^2*(1-c)^2 := by positivity
      have hsq2 : 0 ≤ t^3*(1-c) := by positivity
      nlinarith [hsq,hsq2,pow_nonneg ht 4]
    linarith
  have h4 : 0 ≤ 315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) := by positivity
  have h5 : 315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) ≤ 315*t^3/1024 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hc3 (show 0≤315*t^3 by positivity)
    nlinarith [pow_nonneg ht 4,pow_nonneg ht 5]
  unfold cubicFactor
  rw [abs_le]
  constructor <;> linarith [pow_nonneg ht 3]

/-- Replacing the contrast in the angular multiplier by unity incurs a cubic
error with an explicit quadratic-log-radius dependence. -/
theorem actual_contrast_remainder (t L M : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |cubicFactor t (contrast (t*L) (t*M)) - (1-t/8-15*t^2/128)| ≤
      t^3*(1+2*(L-M)^2) := by
  let c := contrast (t*L) (t*M)
  have h := contrast_bounds (t*L) (t*M)
  change |cubicFactor t c - (1-t/8-15*t^2/128)| ≤ _
  have hi := cubic_factor_remainder t c ht ht1 h.1 h.2.1
  apply hi.trans
  have hc : 1-c ≤ 4*t^2*(L-M)^2 := by
    dsimp [c]
    convert h.2.2 using 1; ring
  have h1 := mul_le_mul_of_nonneg_left hc (show 0≤t/8 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc (show 0≤15*t^2/64 by positivity)
  have h3 : t^4*(L-M)^2 ≤ t^3*(L-M)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  nlinarith

#print axioms contrast_bounds
#print axioms cubic_factor_remainder
#print axioms actual_contrast_remainder

end

end ShellMeanAngular

namespace ShellMeanProduct

open ShellMeanTaylor ShellMeanAngular

/-- Uniform pointwise quadratic expansion of the cubic angular-mean kernel,
with explicit error polynomial integrable under all logarithmic shell laws. -/
theorem normalized_cubic_mean_remainder (t L M : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    |Real.sqrt ((Real.exp (-(2*(t*L)))+Real.exp (-(2*(t*M))))/2) *
        cubicFactor t (contrast (t*L) (t*M)) -
      (1-t*(L+M)/2-t/8+t^2*((L^2+M^2)/2-(L+M)^2/8+(L+M)/16-15/128))|
    ≤ t^3*(2+3*(L+M)^2+2*(L+M)^3) := by
  let S := L+M
  let Q := (L^2+M^2)/2-S^2/8
  let F := Real.sqrt ((Real.exp (-(2*(t*L)))+Real.exp (-(2*(t*M))))/2)
  let P := 1-t*S/2+t^2*Q
  let B := 1-t/8-15*t^2/128
  let A := cubicFactor t (contrast (t*L) (t*M))
  let T := 1-t*S/2-t/8+t^2*(Q+S/16-15/128)
  change |F*A-T| ≤ t^3*(2+3*S^2+2*S^3)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hQ : 0 ≤ Q := by
    dsimp [Q,S]
    nlinarith [sq_nonneg (L-M),sq_nonneg L,sq_nonneg M]
  have hQ1 : Q ≤ S^2/2 := by
    dsimp [Q,S]
    nlinarith [mul_nonneg hL hM, sq_nonneg (L+M)]
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hF1 : F ≤ 1 := by
    dsimp [F]
    rw [Real.sqrt_le_one]
    have h1 : Real.exp (-(2*(t*L))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h2 : Real.exp (-(2*(t*M))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith
  have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hB1 : B ≤ 1 := by dsimp [B]; linarith [sq_nonneg t]
  have hFA : |A - B| ≤ t^3*(1+2*(L-M)^2) := actual_contrast_remainder t L M ht ht1
  have hFP : |F - P| ≤ 2*t^3*S^3 := by
    have h := normalized_kernel_remainder (t*L) (t*M) (by positivity) (by positivity)
    convert h using 1
    · congr 1
      dsimp [F,P,S,Q]
      ring
    · dsimp [S]
      ring
  have hFA' : |F*(A-B)| ≤ t^3*(1+2*S^2) := by
    rw [abs_mul, abs_of_nonneg hF]
    have h1 : F*|A - B| ≤ |A - B| := by
      simpa using mul_le_mul_of_nonneg_right hF1 (abs_nonneg (A-B))
    have h2 : (L-M)^2 ≤ S^2 := by dsimp [S]; nlinarith [mul_nonneg hL hM]
    have h3 := mul_le_mul_of_nonneg_left (show 1+2*(L-M)^2≤1+2*S^2 by linarith) (pow_nonneg ht 3)
    exact h1.trans (hFA.trans h3)
  have hFP' : |(F-P)*B| ≤ 2*t^3*S^3 := by
    rw [abs_mul, abs_of_nonneg hB]
    have h1 : |F - P| * B ≤ |F - P| := by
      simpa using mul_le_mul_of_nonneg_left hB1 (abs_nonneg (F-P))
    exact h1.trans hFP
  have hPoly : P*B-T = 15*t^3*S/256-t^3*Q/8-15*t^4*Q/128 := by
    dsimp [P,B,T]
    ring
  have hPoly' : |P*B-T| ≤ t^3*(1+S^2) := by
    rw [hPoly]
    have h1 : 0 ≤ 15*t^3*S/256 := by positivity
    have h2 : 0 ≤ t^3*Q/8 := by positivity
    have h3 : 0 ≤ 15*t^4*Q/128 := by positivity
    have ht4 : t^4 ≤ t^3 := by nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
    have h4 := mul_le_mul_of_nonneg_right ht4 hQ
    have h5 := mul_le_mul_of_nonneg_left hQ1 (pow_nonneg ht 3)
    have h6 : S ≤ 1+S^2 := by nlinarith [sq_nonneg (S-1/2)]
    have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg ht 3)
    rw [abs_le]
    constructor <;> nlinarith
  have he : F*A-T = F*(A-B)+(F-P)*B+(P*B-T) := by ring
  rw [he]
  calc
    _ ≤ |F*(A-B)+(F-P)*B| + |P*B-T| := abs_add_le _ _
    _ ≤ |F*(A-B)| + |(F-P)*B| + |P*B-T| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ t^3*(2+3*S^2+2*S^3) := by linarith

#print axioms normalized_cubic_mean_remainder

end ShellMeanProduct
