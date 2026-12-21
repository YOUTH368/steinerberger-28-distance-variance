import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace ShellAngularOctic

private theorem yPowers {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    y^5 ≤ y^4 ∧ y^6 ≤ y^4 := by
  have h5 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 4)
  have h6 := mul_le_mul_of_nonneg_left h1 (pow_nonneg h0 5)
  constructor
  · nlinarith only [h5]
  · nlinarith only [h5, h6]

private theorem innerQuartic {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    let P := 1-y/2-y^2/8-y^3/16
    0 ≤ P-Real.sqrt (1-y) ∧ P-Real.sqrt (1-y) ≤ (5/16)*y^4 := by
  dsimp only
  let P := 1-y/2-y^2/8-y^3/16
  let s := Real.sqrt (1-y)
  change 0 ≤ P-s ∧ P-s ≤ (5/16)*y^4
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hp : 5/16 ≤ P := by dsimp [P]; linarith
  have hs := Real.sqrt_nonneg (1-y)
  have hs2 : s^2 = 1-y := Real.sq_sqrt (sub_nonneg.mpr h1)
  have hidentity : P^2-s^2 = 5*y^4/64+y^5/64+y^6/256 := by rw [hs2]; dsimp [P]; ring
  have hsq : 0 ≤ P^2-s^2 := by rw [hidentity]; positivity
  have hsP : s ≤ P := (sq_le_sq₀ hs (by linarith)).mp (by linarith)
  have hpows := yPowers h0 h1
  have hsqUpper : P^2-s^2 ≤ 25/256*y^4 := by rw [hidentity]; linarith only [hpows.1,hpows.2]
  have hmul : (P-s)*(5/16) ≤ (P-s)*(P+s) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsP)
  constructor
  · exact sub_nonneg.mpr hsP
  · nlinarith only [hmul,hsqUpper]

/-- Eighth-order error for the symmetric square-root kernel on its full support. -/
theorem symmetric_sqrt_octic {x : ℝ} (hx : |x| ≤ 1) :
    let p := 1-x^2/8-5*x^4/128-21*x^6/1024
    let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
    0 ≤ p-S ∧ p-S ≤ (1/4)*x^8 := by
  dsimp only
  let y := x^2
  let S := (Real.sqrt (1+x)+Real.sqrt (1-x))/2
  let p := 1-y/8-5*y^2/128-21*y^3/1024
  let P := 1-y/2-y^2/8-y^3/16
  let s := Real.sqrt (1-y)
  rw [show x^4 = y^2 by dsimp [y]; ring,
      show x^6 = y^3 by dsimp [y]; ring,
      show x^8 = y^4 by dsimp [y]; ring]
  change 0 ≤ p-S ∧ p-S ≤ (1/4)*y^4
  have h0 : 0 ≤ y := sq_nonneg _
  have h1 : y ≤ 1 := by simpa [y,sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 2
  have hy3 : y^3 ≤ 1 := by simpa using pow_le_pow_left₀ h0 h1 3
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hp : (4:ℝ)/5 ≤ p := by dsimp [p]; linarith
  have hra : 0 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hrb : 0 ≤ 1-x := by linarith [(abs_le.mp hx).2]
  have hSsq : S^2 = (1+s)/2 := by
    have hh : Real.sqrt (1+x)*Real.sqrt (1-x) = s := by
      rw [← Real.sqrt_mul hra]
      dsimp [s,y]
      congr 1
      ring
    dsimp [S]
    nlinarith only [Real.sq_sqrt hra, Real.sq_sqrt hrb, hh]
  have hP : 0 ≤ P-s ∧ P-s ≤ (5/16)*y^4 := innerQuartic h0 h1
  have hrem : p^2-(1+P)/2 = (109/16384)*y^4+(105/65536)*y^5+(441/1048576)*y^6 := by
    dsimp [p,P]
    ring
  have hrem0 : 0 ≤ p^2-(1+P)/2 := by rw [hrem]; positivity
  have hrem1 : p^2-(1+P)/2 ≤ (1/100)*y^4 := by
    rw [hrem]
    have hy56 := yPowers h0 h1
    linarith only [hy56.1,hy56.2,pow_nonneg h0 4]
  have hSp : S ≤ p := (sq_le_sq₀ hs (by linarith)).mp (by rw [hSsq]; linarith [hP.1])
  have hmul : (p-S)*(4/5) ≤ (p-S)*(p+S) :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hSp)
  have hdiff : p^2-S^2 ≤ (1/5)*y^4 := by
    rw [hSsq]
    linarith only [hrem1,hP.2,pow_nonneg h0 4]
  exact ⟨sub_nonneg.mpr hSp, by nlinarith only [hmul,hdiff]⟩

#print axioms symmetric_sqrt_octic

end ShellAngularOctic
