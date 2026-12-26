/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology

namespace VarianceRadialMonotonic

/-- Convexity of sinh on the positive half-line, in a useful scaling form. -/
theorem sinh_mul_ge {d y : ℝ} (hd : 1 ≤ d) (hy : 0 ≤ y) :
    d * Real.sinh y ≤ Real.sinh (d*y) := by
  have hderiv (x : ℝ) :
      HasDerivAt (fun t : ℝ => Real.sinh (d*t) - d*Real.sinh t)
        (Real.cosh (d*x)*d - d*Real.cosh x) x := by
    have hh := ((Real.hasDerivAt_sinh (d*x)).comp x ((hasDerivAt_id x).const_mul d)).sub
      ((Real.hasDerivAt_sinh x).const_mul d)
    change HasDerivAt (fun t : ℝ => Real.sinh (d*t) - d*Real.sinh t)
      (Real.cosh (d*x)*(d*1) - d*Real.cosh x) x at hh
    simpa only [mul_one] using hh
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh (d*t) - d*Real.sinh t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · fun_prop
    · intro x hx
      exact (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici,mem_Ioi] at hx
      rw [(hderiv x).deriv]
      have hdx : x ≤ d*x := by nlinarith
      have hc : Real.cosh x ≤ Real.cosh (d*x) := Real.cosh_le_cosh.mpr
        (by rw [abs_of_pos hx,abs_of_nonneg (by positivity : 0 ≤ d*x)]; exact hdx)
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ d by linarith)]
  have h := hmono (by norm_num : (0:ℝ) ∈ Ici 0) (show y ∈ Ici 0 from hy) hy
  simpa using h

noncomputable def radialHyp (d x : ℝ) : ℝ :=
  Real.sinh x * Real.cosh (d*x) / (Real.cosh x * Real.sinh (d*x))

/-- The exact radial factor delta*coth(d*atanh delta) increases in the
positive logarithmic gap x=atanh delta. This proof works for every real d>=1. -/
theorem radialHyp_monotoneOn {d : ℝ} (hd : 1 ≤ d) :
    MonotoneOn (radialHyp d) (Ioi 0) := by
  have dd : 0 < d := by linarith
  have hden (x : ℝ) (hx : 0 < x) : Real.cosh x * Real.sinh (d*x) ≠ 0 :=
    (mul_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos dd hx))).ne'
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (radialHyp d)
        ((Real.cosh (d*x)*Real.sinh (d*x) - d*Real.sinh x*Real.cosh x) /
          (Real.cosh x*Real.sinh (d*x))^2) x := by
    have hN := (Real.hasDerivAt_sinh x).mul
      ((Real.hasDerivAt_cosh (d*x)).comp x ((hasDerivAt_id x).const_mul d))
    have hD := (Real.hasDerivAt_cosh x).mul
      ((Real.hasDerivAt_sinh (d*x)).comp x ((hasDerivAt_id x).const_mul d))
    have hF := hN.div hD (hden x hx)
    simp only [mul_one] at hF
    change HasDerivAt (radialHyp d)
      (((Real.cosh x*Real.cosh (d*x)+Real.sinh x*(Real.sinh (d*x)*d))*
        (Real.cosh x*Real.sinh (d*x))-(Real.sinh x*Real.cosh (d*x))*
        (Real.sinh x*Real.sinh (d*x)+Real.cosh x*(Real.cosh (d*x)*d))) /
        (Real.cosh x*Real.sinh (d*x))^2) x at hF
    convert hF using 1
    congr 1
    have h₁ := Real.cosh_sq_sub_sinh_sq x
    have h₂ := Real.cosh_sq_sub_sinh_sq (d*x)
    symm
    calc
      _ = (Real.cosh x^2-Real.sinh x^2)*Real.cosh (d*x)*Real.sinh (d*x) -
          d*Real.sinh x*Real.cosh x*(Real.cosh (d*x)^2-Real.sinh (d*x)^2) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · unfold radialHyp
    exact (by fun_prop : Continuous (fun x : ℝ => Real.sinh x * Real.cosh (d*x))).continuousOn.div
      (by fun_prop) (fun x hx => hden x hx)
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hderiv x hx).deriv]
    apply div_nonneg _ (sq_nonneg _)
    have hx0 : 0 < x := hx
    have h := sinh_mul_ge hd (show 0 ≤ 2*x by linarith)
    rw [show d*(2*x)=2*(d*x) by ring,Real.sinh_two_mul,Real.sinh_two_mul] at h
    nlinarith only [h]

#print axioms sinh_mul_ge
#print axioms radialHyp_monotoneOn

private theorem sinh_div_cosh_of_exp_sq {x t : ℝ} (_ht : 0 < t)
    (h : Real.exp x^2=t⁻¹) :
    Real.sinh x/Real.cosh x=(1-t)/(1+t) := by
  let E := Real.exp x
  have hE : 0 < E := Real.exp_pos _
  have htEq : t=(E^2)⁻¹ := by rw [show E^2=t⁻¹ from h,inv_inv]
  rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
  change (E-E⁻¹)/2/((E+E⁻¹)/2)=(1-t)/(1+t)
  rw [htEq]
  field_simp [hE.ne',show E^2+1≠0 by positivity]

private theorem cosh_div_sinh_of_exp_sq {x t : ℝ} (hx : 0 < x)
    (ht : 0 < t) (ht₁ : t<1) (h : Real.exp x^2=t⁻¹) :
    Real.cosh x/Real.sinh x=(1+t)/(1-t) := by
  let E := Real.exp x
  have hE : 0 < E := Real.exp_pos _
  have hEs : 1 < E := Real.one_lt_exp_iff.mpr hx
  have hE' : E^2-1≠0 := by nlinarith [mul_pos (show 0<E-1 by linarith) (show 0<E+1 by positivity)]
  have hRs : E-E⁻¹≠0 := by
    have hh : (E-E⁻¹)*E=E^2-1 := by field_simp [hE.ne']
    intro he
    rw [he,zero_mul] at hh
    exact hE' hh.symm
  rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg]
  change (E+E⁻¹)/2/((E-E⁻¹)/2)=(1+t)/(1-t)
  calc
    _ = (E^2+1)/(E^2-1) := by field_simp [hE.ne',hE',hRs]
    _ = _ := by
      rw [show E^2=t⁻¹ from h]
      field_simp [ht.ne',show 1-t≠0 by linarith]

/-- Hyperbolic radial factor evaluated by exact integer powers. -/
theorem radialHyp_eq_pow_ratio {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (ht₁ : t<1) :
    radialHyp d (-Real.log t/2) =
      ((1-t)/(1+t))*((1+t^d)/(1-t^d)) := by
  let x := -Real.log t/2
  have hx : 0 < x := by unfold x; linarith [Real.log_neg ht ht₁]
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have htd : t^d < 1 := by simpa using pow_lt_pow_left₀ ht₁ ht.le hd.ne'
  have he : Real.exp x^2=t⁻¹ := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*x=-Real.log t by unfold x; ring,Real.exp_neg,Real.exp_log ht]
  have hed : Real.exp ((d:ℝ)*x)^2=(t^d)⁻¹ := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*((d:ℝ)*x)=-((d:ℝ)*Real.log t) by unfold x; ring,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log ht]
  have h₁ := sinh_div_cosh_of_exp_sq ht he
  have h₂ := cosh_div_sinh_of_exp_sq (mul_pos hdR hx) (pow_pos ht _) htd hed
  change radialHyp d x=_
  unfold radialHyp
  rw [show Real.sinh x*Real.cosh ((d:ℝ)*x)/(Real.cosh x*Real.sinh ((d:ℝ)*x))=
    (Real.sinh x/Real.cosh x)*(Real.cosh ((d:ℝ)*x)/Real.sinh ((d:ℝ)*x)) by ring]
  rw [h₁,h₂]

/-- The rational radial factor decreases as the inner/outer radius ratio increases. -/
theorem radial_factor_antitone {d : ℕ} (hd : 0 < d) {c t : ℝ}
    (hc : 0 < c) (hct : c ≤ t) (ht : t < 1) :
    ((1-t)/(1+t))*((1+t^d)/(1-t^d)) ≤
    ((1-c)/(1+c))*((1+c^d)/(1-c^d)) := by
  have hcp : c<1 := hct.trans_lt ht
  have htp : 0<t := hc.trans_le hct
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hxc : 0 < -Real.log c/2 := by linarith [Real.log_neg hc hcp]
  have hxt : 0 < -Real.log t/2 := by linarith [Real.log_neg htp ht]
  have hlog : Real.log c ≤ Real.log t := Real.log_le_log hc hct
  have hF := radialHyp_monotoneOn hd₁ (show -Real.log t/2 ∈ Ioi (0:ℝ) from hxt)
    (show -Real.log c/2 ∈ Ioi (0:ℝ) from hxc) (by linarith)
  rw [radialHyp_eq_pow_ratio hd htp ht,radialHyp_eq_pow_ratio hd hc hcp] at hF
  exact hF

#print axioms radialHyp_eq_pow_ratio
#print axioms radial_factor_antitone

end VarianceRadialMonotonic
