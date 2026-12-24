/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
namespace OutwardTopGraph

/-- Scalar calibrated signed radial profile. -/
def calibratedRadialValue (T u:ℝ) : ℝ :=
  if u≤T then 1-((1+T^2/2)/T)*u+u^2/2 else 0

/-- Radius at which the limiting normalized signed radial excess crosses
a fixed positive level τ between 0 and 1. -/
def calibratedRadialLevelRadius (T τ:ℝ) : ℝ :=
  let c := (1+T^2/2)/T
  c-Real.sqrt (c^2-2*(1-τ))

/-- Exact positive superlevel shape of the calibrated radial profile is
one disk; the exterior zero region and the negative annulus introduce
no extra components. -/
theorem calibrated_radial_level_radius_spec {T τ:ℝ}
    (hT:0<T) (hτ:0<τ) (hτ1:τ<1) :
    0<calibratedRadialLevelRadius T τ ∧ calibratedRadialLevelRadius T τ<T ∧
    calibratedRadialValue T (calibratedRadialLevelRadius T τ)=τ ∧
    ∀ u:ℝ, 0≤u → (τ≤calibratedRadialValue T u ↔ u≤calibratedRadialLevelRadius T τ) := by
  let c := (1+T^2/2)/T
  let q := c^2-2*(1-τ)
  let s := Real.sqrt q
  let a := c-s
  let b := c+s
  have hc : 0<c := by unfold c; positivity
  have hcEq : c*T=1+T^2/2 := by unfold c; field_simp
  have hc2 : 2≤c^2 := by
    have H : c=1/T+T/2 := by unfold c; field_simp
    rw [H]
    have hprod : (1/T)*T=1 := by field_simp
    nlinarith only [sq_nonneg (1/T-T/2),hprod]
  have hq : 0<q := by unfold q; linarith
  have hs : 0<s := Real.sqrt_pos.2 hq
  have hs2 : s^2=q := Real.sq_sqrt hq.le
  have hsc : s<c := by
    apply (sq_lt_sq₀ hs.le hc.le).1
    rw [hs2]
    unfold q
    linarith
  have ha : 0<a := by unfold a; linarith
  have hab : a<b := by unfold a b; linarith
  have hfactor (u:ℝ) :
      1-c*u+u^2/2-τ=(u-a)*(u-b)/2 := by
    unfold a b
    unfold q at hs2
    nlinarith only [hs2]
  have hTneg : (T-a)*(T-b)<0 := by
    -- Use the direct calibrated relation at T rather than expanding c.
    nlinarith only [hfactor T,hcEq,hτ]
  have haT : a<T := by
    by_contra! h
    have h1 : T-a≤0 := by linarith
    have h2 : T-b≤0 := by linarith
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h1 h2)) hTneg
  have hTb : T<b := by
    by_contra! h
    have h1 : 0≤T-a := by linarith
    have h2 : 0≤T-b := by linarith
    exact (not_lt_of_ge (mul_nonneg h1 h2)) hTneg
  have hdef : calibratedRadialLevelRadius T τ=a := rfl
  rw [hdef]
  refine ⟨ha,haT,?_,?_⟩
  · unfold calibratedRadialValue
    rw [if_pos haT.le]
    change 1-c*a+a^2/2=τ
    have H := hfactor a
    rw [sub_self,zero_mul,zero_div] at H
    linarith
  · intro u _hu
    unfold calibratedRadialValue
    by_cases hUT:u≤T
    · rw [if_pos hUT]
      change (τ≤1-c*u+u^2/2 ↔ u≤a)
      have H := hfactor u
      have hub : u-b<0 := by linarith
      constructor
      · intro hg
        by_contra! hua
        have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hua) hub
        linarith
      · intro hua
        have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hua) hub.le
        linarith
    · rw [if_neg hUT]
      constructor
      · intro hn
        linarith
      · intro hua
        exact False.elim (hUT (hua.trans haT.le))

end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_radial_level_radius_spec
