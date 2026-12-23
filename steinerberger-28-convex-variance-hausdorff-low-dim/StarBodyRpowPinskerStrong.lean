/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Topology
namespace ConvexDistancePolar

/-- The reciprocal power pair on a probability-weighted line of mean one
has a universal lower bound four. This is the curvature input. -/
theorem two_bin_power_curvature {p q a b k : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (ha : 0 < a) (hb : 0 < b) (hab : p*a+q*b=1)
    (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    4 ≤ (a^(k-2))/p + (b^(k-2))/q := by
  let A := p*a^(2-k)
  let B := q*b^(2-k)
  have hA : 0 < A := mul_pos hp (Real.rpow_pos_of_pos ha _)
  have hB : 0 < B := mul_pos hq (Real.rpow_pos_of_pos hb _)
  have hJ := (Real.concaveOn_rpow (by linarith : 0 ≤ 2-k) (by linarith : 2-k ≤ 1)).2
    (show a ∈ Ici 0 from ha.le) (show b ∈ Ici 0 from hb.le) hp.le hq.le hpq
  change p*a^(2-k)+q*b^(2-k) ≤ (p*a+q*b)^(2-k) at hJ
  rw [hab,Real.one_rpow] at hJ
  change A+B ≤ 1 at hJ
  have hprod : 4*(A*B) ≤ A+B := by
    have hh := mul_le_mul_of_nonneg_left hJ (show 0 ≤ A+B by positivity)
    nlinarith only [hh, sq_nonneg (A-B)]
  have hInv : 4 ≤ A⁻¹+B⁻¹ := by
    apply (mul_le_mul_iff_left₀ (mul_pos hA hB)).mp
    have he : (A⁻¹+B⁻¹)*(A*B)=A+B := by field_simp [hA.ne',hB.ne']; ring
    rw [he]
    linarith only [hprod]
  have hAe : A⁻¹ = a^(k-2)/p := by
    unfold A
    rw [mul_inv,show k-2= -(2-k) by ring,Real.rpow_neg ha.le,div_eq_mul_inv]
    ring
  have hBe : B⁻¹ = b^(k-2)/q := by
    unfold B
    rw [mul_inv,show k-2= -(2-k) by ring,Real.rpow_neg hb.le,div_eq_mul_inv]
    ring
  simpa only [hAe,hBe] using hInv

/-- A doubled quadratic lower bound for the exact angular two-bin power
profile. The factor two over the radial-exchange quadratic arises
from concavity of the complementary exponent. -/
theorem two_bin_rpow_quadratic_lt {p k x : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hx0 : 0 ≤ x) (hxp : x < p) :
    2*k*(k-1)*x^2 ≤ p*(1-x/p)^k+(1-p)*(1+x/(1-p))^k-1 := by
  let q := 1-p
  have hq : 0 < q := by dsimp [q]; linarith
  let f (y : ℝ) := p*(1-y/p)^k+q*(1+y/q)^k-1-2*k*(k-1)*y^2
  let g (y : ℝ) := k*((1+y/q)^(k-1)-(1-y/p)^(k-1))-4*k*(k-1)*y
  let gp (y : ℝ) := k*(k-1)*((1-y/p)^(k-2)/p+(1+y/q)^(k-2)/q-4)
  have hab (y : ℝ) (hy : y∈Icc (0:ℝ) x) : 0<1-y/p ∧ 0<1+y/q := by
    constructor
    · have h := (div_lt_iff₀ hp).mpr (show y<1*p by linarith [hy.2,hxp])
      linarith
    · have h := div_nonneg hy.1 hq.le
      linarith
  have hfd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt f (g y) y := by
    obtain ⟨ha,hb⟩ := hab y hy
    have h1 := (Real.hasDerivAt_rpow_const (p:=k) (Or.inl ha.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).div_const p))
    have h2 := (Real.hasDerivAt_rpow_const (p:=k) (Or.inl hb.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add ((hasDerivAt_id y).div_const q))
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (2*k*(k-1))
    have hh := (((h1.const_mul p).add (h2.const_mul q)).sub_const 1).sub h3
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [f,g,Function.comp_def]) |
      (dsimp [f,g,Function.comp_def]; field_simp [hp.ne',hq.ne']; ring)
  have hgd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt g (gp y) y := by
    obtain ⟨ha,hb⟩ := hab y hy
    have h1 := (Real.hasDerivAt_rpow_const (p:=k-1) (Or.inl ha.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_id y).div_const p))
    have h2 := (Real.hasDerivAt_rpow_const (p:=k-1) (Or.inl hb.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add ((hasDerivAt_id y).div_const q))
    have hh := ((h2.sub h1).const_mul k).sub ((hasDerivAt_id y).const_mul (4*k*(k-1)))
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [g,gp,Function.comp_def]; try rw [show k-1-1=k-2 by ring]) |
      (dsimp [g,gp,Function.comp_def]; try rw [show k-1-1=k-2 by ring]; ring)
  have hgmono : MonotoneOn g (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hgd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hgd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hgd y hmem).deriv]
      obtain ⟨ha,hb⟩ := hab y hmem
      have hmean : p*(1-y/p)+q*(1+y/q)=1 := by
        field_simp [hp.ne',hq.ne']
        dsimp [q]
        ring
      exact mul_nonneg (by positivity) (sub_nonneg.mpr
        (two_bin_power_curvature hp hq (by dsimp [q]; ring) ha hb hmean hk hk2))
  have hgnonneg (y : ℝ) (hy : y∈Icc (0:ℝ) x) : 0≤g y := by
    have h := hgmono (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx0⟩) hy hy.1
    simpa [g] using h
  have hfmono : MonotoneOn f (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hfd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hfd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hfd y hmem).deriv]
      exact hgnonneg y hmem
  have h := hfmono (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x∈Icc 0 x from ⟨hx0,le_rfl⟩) hx0
  have hf0 : f 0=0 := by simp [f,q]
  rw [hf0] at h
  dsimp [f,q] at h
  linarith

theorem two_bin_rpow_quadratic {p k x : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (hx0 : 0 ≤ x) (hxp : x ≤ p) :
    2*k*(k-1)*x^2 ≤ p*(1-x/p)^k+(1-p)*(1+x/(1-p))^k-1 := by
  rcases lt_or_eq_of_le hxp with h|he
  · exact two_bin_rpow_quadratic_lt hp hp1 hk hk2 hx0 h
  subst x
  let f (y : ℝ) := p*(1-y/p)^k+(1-p)*(1+y/(1-p))^k-1-2*k*(k-1)*y^2
  have hc : Continuous f := by
    have hr : Continuous (fun x : ℝ => x^k) := Real.continuous_rpow_const (by linarith : 0≤k)
    unfold f
    fun_prop
  have hn : ∀ᶠ y : ℝ in 𝓝[<] p, 0≤f y := by
    filter_upwards [self_mem_nhdsWithin (s:=Iio p),(eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds] with y hy hy0
    have h := two_bin_rpow_quadratic_lt hp hp1 hk hk2 hy0.le hy
    dsimp [f]
    linarith
  have h : 0≤f p := le_of_tendsto_of_tendsto tendsto_const_nhds hc.continuousAt.continuousWithinAt hn
  dsimp [f] at h
  linarith

#print axioms two_bin_power_curvature
#print axioms two_bin_rpow_quadratic
end ConvexDistancePolar
