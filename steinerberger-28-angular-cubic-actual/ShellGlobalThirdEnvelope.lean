/- SPDX-License-Identifier: MIT -/
import ShellMeanThirdTaylor
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open ShellMeanTaylor ShellMeanAngular ShellMeanProduct
namespace ShellMeanThird

/-- Third-order polynomial in the logarithmic radial variables; identical
to the private Taylor polynomial used in ShellMeanThirdTaylor. -/
def uniformPoly3 (t x y : ℝ) : ℝ :=
  1+x-t/8 + (x^2/2+y^2/4-15*t^2/128-t*x/8) +
    (x^3/6+x*y^2/4-75*t^3/1024+t*y^2/8-15*t^2*x/128-t*(x^2/2+y^2/4)/8)

private theorem uniform_poly3_growth {p t x y : ℝ} (hp : 1≤p)
    (ht : |t|≤p) (hx : |x|≤p) (hy : |y|≤p) : |uniformPoly3 t x y| ≤ 10*p^3 := by
  have hp0 : 0≤p := by linarith
  have hp13 : p≤p^3 := by simpa using pow_le_pow_right₀ hp (show 1≤3 by decide)
  have hp23 : p^2≤p^3 := pow_le_pow_right₀ hp (show 2≤3 by decide)
  have hp03 : (1:ℝ)≤p^3 := by simpa using pow_le_pow_right₀ hp (show 0≤3 by decide)
  have hT3 := ht.trans hp13
  have hX3 := hx.trans hp13
  have hT2 : |t^2|≤p^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hX2 : |x^2|≤p^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hY2 : |y^2|≤p^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hT23 := hT2.trans hp23
  have hX23 := hX2.trans hp23
  have hY23 := hY2.trans hp23
  have hTX3 : |t*x|≤p^3 := by
    rw [abs_mul]
    have h := mul_le_mul ht hx (abs_nonneg x) hp0
    nlinarith only [h,hp23]
  have hT33 : |t^3|≤p^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht 3
  have hX33 : |x^3|≤p^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hXY23 : |x*y^2|≤p^3 := by
    rw [abs_mul]
    have h := mul_le_mul hx hY2 (abs_nonneg _) hp0
    nlinarith only [h]
  have hTY23 : |t*y^2|≤p^3 := by
    rw [abs_mul]
    have h := mul_le_mul ht hY2 (abs_nonneg _) hp0
    nlinarith only [h]
  have hT2X3 : |t^2*x|≤p^3 := by
    rw [abs_mul]
    have h := mul_le_mul hT2 hx (abs_nonneg _) (sq_nonneg p)
    nlinarith only [h]
  have hTX23 : |t*x^2|≤p^3 := by
    rw [abs_mul]
    have h := mul_le_mul ht hX2 (abs_nonneg _) hp0
    nlinarith only [h]
  have hOne : |(1:ℝ)|≤p^3 := by simpa using hp03
  apply abs_le.mpr
  unfold uniformPoly3
  constructor <;> linarith only [(abs_le.mp hT3).1,(abs_le.mp hT3).2,(abs_le.mp hX3).1,(abs_le.mp hX3).2,(abs_le.mp hT23).1,(abs_le.mp hT23).2,(abs_le.mp hX23).1,(abs_le.mp hX23).2,(abs_le.mp hY23).1,(abs_le.mp hY23).2,(abs_le.mp hTX3).1,(abs_le.mp hTX3).2,(abs_le.mp hT33).1,(abs_le.mp hT33).2,(abs_le.mp hX33).1,(abs_le.mp hX33).2,(abs_le.mp hXY23).1,(abs_le.mp hXY23).2,(abs_le.mp hTY23).1,(abs_le.mp hTY23).2,(abs_le.mp hT2X3).1,(abs_le.mp hT2X3).2,(abs_le.mp hTX23).1,(abs_le.mp hTX23).2,(abs_le.mp hOne).1,(abs_le.mp hOne).2]

private theorem factor_mem_unit {t c : ℝ} (ht : 0≤t) (ht1 : t≤1)
    (hc : 0≤c) (hc1 : c≤1) : 0≤cubicFactor t c ∧ cubicFactor t c≤1 := by
  have htc : t*c≤1 := by nlinarith only [mul_le_mul ht1 hc1 hc (by norm_num : (0:ℝ)≤1)]
  have htc0 : 0≤t*c := by positivity
  have htc2 := pow_le_pow_left₀ htc0 htc 2
  have htc3 := pow_le_pow_left₀ htc0 htc 3
  have h2 : 15*t^2*c^2/(128*(1+2*t)) ≤ 15/128 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [htc2,ht]
  have h3 : 315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) ≤ 315/1024 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [htc3,ht,sq_nonneg t]
  have ha : 0≤t*c/8 := by positivity
  have hb : 0≤15*t^2*c^2/(128*(1+2*t)) := by positivity
  have hd : 0≤315*t^3*c^3/(1024*(1+2*t)*(1+4*t)) := by positivity
  unfold cubicFactor
  constructor <;> linarith only [htc,h2,h3,ha,hb,hd]

/-- Pointwise fourth-order estimate with no small-log cutoff. Choosing
B=1+L+M for nonnegative radial logarithms L,M makes the envelope integrable
uniformly over all shells including the zero-inner-radius endpoint. -/
theorem actual_kernel_third_error_global {t B a b : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hB : 1≤B)
    (ha : 0≤a) (hb : 0≤b) (haB : a≤B*t) (hbB : b≤B*t) :
    let x := -(a+b)/2
    let y := b-a
    |Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)*
      cubicFactor t (contrast a b)-uniformPoly3 t x y|≤216*B^6*t^4 := by
  dsimp only
  let x := -(a+b)/2
  let y := b-a
  let F := Real.sqrt ((Real.exp (-(2*a))+Real.exp (-(2*b)))/2)
  let A := cubicFactor t (contrast a b)
  let P := uniformPoly3 t x y
  have hB0 : 0≤B := by linarith
  have hB13 : B≤B^3 := by simpa using pow_le_pow_right₀ hB (show 1≤3 by decide)
  have hB23 : B^2≤B^3 := pow_le_pow_right₀ hB (show 2≤3 by decide)
  have hB03 : (1:ℝ)≤B^3 := by simpa using pow_le_pow_right₀ hB (show 0≤3 by decide)
  have hB46 : B^4≤B^6 := pow_le_pow_right₀ hB (show 4≤6 by decide)
  have hB26 : B^2≤B^6 := pow_le_pow_right₀ hB (show 2≤6 by decide)
  have hB06 : (1:ℝ)≤B^6 := by simpa using pow_le_pow_right₀ hB (show 0≤6 by decide)
  by_cases hsmall : B*t≤1
  · have h := actual_kernel_third_error ht ht1 hB0 hsmall ha hb haB hbB
    change |F*A-P|≤_ at h
    have hsum : 1+B+B^2+B^3≤4*B^3 := by linarith only [hB13,hB23,hB03]
    have hs2 := pow_le_pow_left₀ (show 0≤1+B+B^2+B^3 by positivity) hsum 2
    have hC : 8*B^4+20*B^2+1+64*B^2+5+22*B^4+6*(1+B+B^2+B^3)^2 ≤ 216*B^6 := by
      nlinarith only [hs2,hB46,hB26,hB06]
    exact h.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg ht 4))
  · let q := B*t
    have hq : 1≤q := (lt_of_not_ge hsmall).le
    have hx : |x|≤q := by dsimp [x,q]; rw [abs_of_nonpos (by linarith : -(a+b)/2≤0)]; linarith
    have hy : |y|≤q := by dsimp [y,q]; apply abs_le.mpr; constructor <;> linarith
    have htq : |t|≤q := by rw [abs_of_nonneg ht]; dsimp [q]; nlinarith only [mul_nonneg ht (sub_nonneg.mpr hB)]
    have hP : |P|≤10*q^3 := uniform_poly3_growth hq htq hx hy
    have hF0 : 0≤F := Real.sqrt_nonneg _
    have hF1 : F≤1 := by
      have hEa : Real.exp (-(2*a))≤1 := Real.exp_le_one_iff.mpr (by linarith)
      have hEb : Real.exp (-(2*b))≤1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp [F]
      have hh : (Real.exp (-(2*a))+Real.exp (-(2*b)))/2≤1 := by linarith
      simpa using Real.sqrt_le_sqrt hh
    have hA := factor_mem_unit ht ht1 (contrast_bounds a b).1 (contrast_bounds a b).2.1
    have hK : |F*A|≤1 := by
      rw [abs_of_nonneg (mul_nonneg hF0 hA.1)]
      simpa using mul_le_mul hF1 hA.2 hA.1 (by norm_num : (0:ℝ)≤1)
    have hq34 : q^3≤q^4 := pow_le_pow_right₀ hq (show 3≤4 by decide)
    have hq04 : (1:ℝ)≤q^4 := by simpa using pow_le_pow_right₀ hq (show 0≤4 by decide)
    have hq4 : q^4≤B^6*t^4 := by
      calc
        _ = B^4*t^4 := by dsimp [q]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB46 (pow_nonneg ht 4)
    change |F*A-P|≤_
    calc
      _ ≤ |F*A|+|P| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (F*A) (-P)
      _ ≤ 1+10*q^3 := add_le_add hK hP
      _ ≤ 11*q^4 := by linarith
      _ ≤ 216*B^6*t^4 := by nlinarith only [hq4,show 0≤B^6*t^4 by positivity]

#print axioms actual_kernel_third_error_global
end ShellMeanThird
