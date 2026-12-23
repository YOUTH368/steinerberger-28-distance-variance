/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory
namespace ShellVarianceFourth

def genericPoly4 (t x y : ℝ) : ℝ :=
  1+x-t/8+(x^2/2+y^2/4-15*t^2/128-t*x/8)+
    (x^3/6+x*y^2/4-75*t^3/1024+t*y^2/8-15*t^2*x/128-t*(x^2/2+y^2/4)/8)+
    kernelFourth t x y

/-- Actual expectation of the fourth-order bivariate polynomial under
a product probability law. Requires only scalar moments of the
logarithmic radial variable; no geometric hypotheses. -/
theorem generic_fourth_polynomial (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (L : ℝ→ℝ) (hInt : ∀ k : ℕ, Integrable (fun x=>L x^k) μ) (t : ℝ) :
    let j := fun k : ℕ => ∫ v,L v^k ∂μ
    let T := fun p : ℝ×ℝ => genericPoly4 t (-(t*L p.1+t*L p.2)/2)
      (t*L p.2-t*L p.1)
    Integrable T (μ.prod μ) ∧
    (∫ p,T p ∂μ.prod μ)=
      1-t*(j 1+1/8)+t^2*(3*j 2/4-(j 1)^2/4+j 1/8-15/128)+
      t^3*(-7*j 3/24+j 1*j 2/8+5*j 2/32-7*(j 1)^2/32+15*j 1/128-75/1024)+
      t^4*mean4 (j 1) (j 2) (j 3) (j 4) := by
  dsimp only
  let j (k : ℕ) := ∫ w,L w^k ∂μ
  let m (a b : ℕ) (p : ℝ×ℝ) := L p.1^a*L p.2^b
  have hI (a b : ℕ) : Integrable (m a b) (μ.prod μ) := by
    simpa only [m,smul_eq_mul] using
      (hInt a).smul_prod (hInt b)
  have hJ (a b : ℕ) : ∫ p,m a b p ∂μ.prod μ = j a*j b :=
    integral_prod_mul (μ := μ) (ν := μ) (fun x => L x^a) (fun x => L x^b)
  have hj0 : j 0=1 := by simp [j,Measure.real]
  let c0 := 1-t/8-15*t^2/128-75*t^3/1024+75*t^4/32768
  let c1 := -t/2+t^2/16+15*t^3/256+75*t^4/2048
  let c2 := 3*t^2/8+5*t^3/64+195*t^4/1024
  let c11 := -t^2/4-7*t^3/32-225*t^4/512
  let c3 := -7*t^3/48-17*t^4/384
  let c21 := t^3/16+7*t^4/128
  let c4 := 3*t^4/128
  let c31 := 5*t^4/96
  let c22 := -7*t^4/64
  let T (p : ℝ×ℝ) := c0+c1*(m 1 0 p+m 0 1 p)+c2*(m 2 0 p+m 0 2 p)+
    c11*m 1 1 p+c3*(m 3 0 p+m 0 3 p)+c21*(m 2 1 p+m 1 2 p)+
    c4*(m 4 0 p+m 0 4 p)+c31*(m 3 1 p+m 1 3 p)+c22*m 2 2 p
  have hTeq : (fun p : ℝ×ℝ => genericPoly4 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1))=T := by
    funext p
    dsimp [T,c0,c1,c2,c11,c3,c21,c4,c31,c22,m,genericPoly4,ShellVarianceFourth.kernelFourth]
    simp only [pow_zero,pow_one,mul_one,one_mul]
    ring
  change Integrable (fun p : ℝ×ℝ => genericPoly4 t (-(t*L p.1+t*L p.2)/2) (t*L p.2-t*L p.1)) (μ.prod μ) ∧ _
  rw [hTeq]
  have h0 : Integrable (fun _ : ℝ×ℝ => c0) (μ.prod μ) := integrable_const _
  have h1 := ((hI 1 0).add (hI 0 1)).const_mul c1
  have h2 := ((hI 2 0).add (hI 0 2)).const_mul c2
  have h11 := (hI 1 1).const_mul c11
  have h3 := ((hI 3 0).add (hI 0 3)).const_mul c3
  have h21 := ((hI 2 1).add (hI 1 2)).const_mul c21
  have h4 := ((hI 4 0).add (hI 0 4)).const_mul c4
  have h31 := ((hI 3 1).add (hI 1 3)).const_mul c31
  have h22 := (hI 2 2).const_mul c22
  have hT : Integrable T (μ.prod μ) := (((((((h0.add h1).add h2).add h11).add h3).add h21).add h4).add h31).add h22
  refine ⟨hT,?_⟩
  change (∫ p,T p ∂μ.prod μ)=_
  have he : (∫ p,T p ∂μ.prod μ)=
      c0+c1*(2*j 1)+c2*(2*j 2)+c11*j 1^2+c3*(2*j 3)+c21*(2*j 1*j 2)+c4*(2*j 4)+c31*(2*j 1*j 3)+c22*j 2^2 := by
    unfold T
    erw [integral_add (((((((h0.add h1).add h2).add h11).add h3).add h21).add h4).add h31) h22,
      integral_add ((((((h0.add h1).add h2).add h11).add h3).add h21).add h4) h31,
      integral_add (((((h0.add h1).add h2).add h11).add h3).add h21) h4,
      integral_add ((((h0.add h1).add h2).add h11).add h3) h21,
      integral_add (((h0.add h1).add h2).add h11) h3,
      integral_add ((h0.add h1).add h2) h11,
      integral_add (h0.add h1) h2,
      integral_add h0 h1,integral_const,
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul,integral_const_mul,
      integral_add (hI 1 0) (hI 0 1),integral_add (hI 2 0) (hI 0 2),
      integral_add (hI 3 0) (hI 0 3),integral_add (hI 2 1) (hI 1 2),
      integral_add (hI 4 0) (hI 0 4),integral_add (hI 3 1) (hI 1 3)]
    simp only [hJ,hj0,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    ring
  rw [he]
  unfold c0 c1 c2 c11 c3 c21 c4 c31 c22 ShellVarianceFourth.mean4
  ring

#print axioms generic_fourth_polynomial
end ShellVarianceFourth
