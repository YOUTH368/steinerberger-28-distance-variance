import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Topology
namespace ConvexTwoShellScalar
theorem two_shell_neg_power_midpoint {e x : ℝ} (he : e≤0) (hx0 : 0≤x) (hx1 : x<1) :
    2≤(1+x)^e+(1-x)^e := by
  have hp : 0<1+x := by linarith
  have hm : 0<1-x := by linarith
  have hprod : 0<(1+x)*(1-x) := mul_pos hp hm
  have hprod1 : (1+x)*(1-x)≤1 := by nlinarith [sq_nonneg x]
  have hpow : 1≤((1+x)*(1-x))^e := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hprod hprod1 he
  rw [Real.mul_rpow hp.le hm.le] at hpow
  have hA := Real.rpow_nonneg hp.le e
  have hB := Real.rpow_nonneg hm.le e
  have hsq : 4≤((1+x)^e+(1-x)^e)^2 := by nlinarith [sq_nonneg ((1+x)^e-(1-x)^e)]
  exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (by positivity : 0≤(1+x)^e+(1-x)^e)).1 (by norm_num; exact hsq)

/-- A scalar lower bound for the two adjacent radial shells.
The exponent range includes the dimensions at least two. -/
theorem two_shell_scalar_general_lt_one {a x : ℝ} (ha : 0 ≤ a*(a-1)) (ha2 : a≤2) (hx0 : 0≤x) (hx1 : x<1) :
    a*(a-1)*x^2≤(1+x)^a+(1-x)^a-2 := by
  let f (y : ℝ) := (1+y)^a+(1-y)^a-2-a*(a-1)*y^2
  let g (y : ℝ) := a*((1+y)^(a-1)-(1-y)^(a-1))-2*a*(a-1)*y
  let gp (y : ℝ) := a*(a-1)*((1+y)^(a-2)+(1-y)^(a-2)-2)
  have hfd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt f (g y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (a*(a-1))
    have hh := ((h1.add h2).sub_const 2).sub h3
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [f,g,Function.comp_def]) | (dsimp [f,g,Function.comp_def]; ring)
  have hgd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt g (gp y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have hh := ((h1.sub h2).const_mul a).sub ((hasDerivAt_id y).const_mul (2*a*(a-1)))
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]) | (dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]; ring)
  have hgmono : MonotoneOn g (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hgd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hgd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hgd y hmem).deriv]
      exact mul_nonneg ha (sub_nonneg.mpr
        (two_shell_neg_power_midpoint (by linarith : a-2≤0) hmem.1 (hmem.2.trans_lt hx1)))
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
    (show x∈Icc (0:ℝ) x from ⟨hx0,le_rfl⟩) hx0
  have hf0 : f 0=0 := by norm_num [f]
  rw [hf0] at h
  have h' : 0≤f x := h
  dsimp [f] at h'
  linarith
theorem two_shell_scalar_quartic_lt_one {a x : ℝ} (ha1 : 1<a) (ha2 : a≤2) (hx0 : 0≤x) (hx1 : x<1) :
    a*(a-1)*x^2 + a*(a-1)*(a-2)*(a-3)*x^4/12 ≤ (1+x)^a+(1-x)^a-2 := by
  let c := a*(a-1)*(a-2)*(a-3)/12
  let f (y : ℝ) := (1+y)^a+(1-y)^a-2-a*(a-1)*y^2-c*y^4
  let g (y : ℝ) := a*((1+y)^(a-1)-(1-y)^(a-1))-2*a*(a-1)*y-4*c*y^3
  let gp (y : ℝ) := a*(a-1)*((1+y)^(a-2)+(1-y)^(a-2)-2)-12*c*y^2
  have hfd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt f (g y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (a*(a-1))
    have h4 := ((hasDerivAt_id y).pow 4).const_mul c
    have hh := (((h1.add h2).sub_const 2).sub h3).sub h4
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [f,g,Function.comp_def]) | (dsimp [f,g,Function.comp_def]; ring)
  have hgd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt g (gp y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have h4 := ((hasDerivAt_id y).pow 3).const_mul (4*c)
    have hh := (((h1.sub h2).const_mul a).sub ((hasDerivAt_id y).const_mul (2*a*(a-1)))).sub h4
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]) | (dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]; ring)
  have hgmono : MonotoneOn g (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hgd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hgd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hgd y hmem).deriv]
      have he : 0 ≤ (a-2)*(a-3) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have he' : 0 ≤ (a-2)*(a-2-1) := by
        rw [show a-2-1=a-3 by ring]
        exact he
      have hh := two_shell_scalar_general_lt_one he' (by linarith : a-2≤2) hmem.1 (hmem.2.trans_lt hx1)
      rw [show a-2-1=a-3 by ring] at hh
      have hp : 0 ≤ a*(a-1) := by positivity
      have hh' := mul_le_mul_of_nonneg_left hh hp
      dsimp [gp,c]
      nlinarith only [hh']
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
    (show x∈Icc (0:ℝ) x from ⟨hx0,le_rfl⟩) hx0
  have hf0 : f 0=0 := by norm_num [f]
  rw [hf0] at h
  have h' : 0≤f x := h
  dsimp [f,c] at h'
  linarith

theorem two_shell_scalar_quartic {a x : ℝ} (ha1 : 1<a) (ha2 : a≤2) (hx0 : 0≤x) (hx1 : x≤1) :
    a*(a-1)*x^2+a*(a-1)*(a-2)*(a-3)*x^4/12≤(1+x)^a+(1-x)^a-2 := by
  rcases lt_or_eq_of_le hx1 with h|rfl
  · exact two_shell_scalar_quartic_lt_one ha1 ha2 hx0 h
  let f (y : ℝ) := (1+y)^a+(1-y)^a-2-a*(a-1)*y^2-a*(a-1)*(a-2)*(a-3)*y^4/12
  have hc : Continuous f := by
    have hr : Continuous (fun x : ℝ => x^a) := Real.continuous_rpow_const (by linarith : 0≤a)
    unfold f
    fun_prop
  have hn : ∀ᶠ y : ℝ in 𝓝[<] (1:ℝ), 0≤f y := by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with y hy hy0
    have h := two_shell_scalar_quartic_lt_one ha1 ha2 hy0.le hy
    dsimp [f]
    linarith
  have h : 0≤f 1 := le_of_tendsto_of_tendsto tendsto_const_nhds hc.continuousAt.continuousWithinAt hn
  dsimp [f] at h
  linarith

#print axioms two_shell_scalar_general_lt_one
#print axioms two_shell_scalar_quartic
end ConvexTwoShellScalar
