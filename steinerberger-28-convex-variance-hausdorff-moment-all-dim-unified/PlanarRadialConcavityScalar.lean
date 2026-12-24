/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
noncomputable section
open Set
open scoped Topology
namespace ConvexDistancePolar

/-- If the radial Laplacian of a twice-differentiable planar radial
function is decreasing, so is the radial slope divided by radius.
Consequently its squared-radius profile is concave, including zero. -/
theorem planar_radial_squared_profile_concave (F L : ℝ → ℝ)
    (hF : ContDiff ℝ 2 F)
    (hL : AntitoneOn L (Ioi 0))
    (hEq : ∀ r : ℝ, 0 < r → L r = deriv (deriv F) r + deriv F r / r) :
    ConcaveOn ℝ (Ici 0) (fun s => F (Real.sqrt s)) := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv F) := hF.differentiable_deriv_two
  have hbound (T : ℝ) (hT : 0 < T) : L T * T / 2 ≤ deriv F T := by
    let H (r : ℝ) := r * deriv F r - L T * r^2/2
    have hH (r : ℝ) : HasDerivAt H
        (deriv F r + r * deriv (deriv F) r - L T * r) r := by
      have hp := (hasDerivAt_id r).fun_mul (hdiff' r).hasDerivAt
      have hq := ((hasDerivAt_id r).fun_pow 2).const_mul (L T)
      have hh := hp.fun_sub (hq.div_const 2)
      have hcoeff : 1 * deriv F r + id r * deriv (deriv F) r -
          L T * (((2 : ℕ) : ℝ) * id r ^ (2-1:ℕ) * 1) / 2 =
          deriv F r + r * deriv (deriv F) r - L T * r := by
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
        ring
      rw [hcoeff] at hh
      simpa only [H,id_eq] using hh
    have hm : MonotoneOn H (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro r _
        exact (hH r).continuousAt.continuousWithinAt
      · intro r _
        exact (hH r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        rw [(hH r).deriv]
        have h := mul_le_mul_of_nonneg_right (hL (show r ∈ Ioi 0 from mem_Ioi.mpr hr.1) (show T ∈ Ioi 0 from mem_Ioi.mpr hT) hr.2.le) hr.1.le
        rw [hEq r hr.1, add_mul, div_mul_cancel₀ _ hr.1.ne'] at h
        linarith
    have hb := hm (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      (show T ∈ Icc 0 T from ⟨hT.le,le_rfl⟩) hT.le
    dsimp [H] at hb
    have hb' : 0 ≤ T * deriv F T - L T * T^2/2 := by simpa using hb
    have hprod : 0 ≤ T * (deriv F T - L T*T/2) := by convert hb' using 1; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hT)
  have hmono : AntitoneOn (fun r => deriv F r / r) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · intro r hr
      exact ((hdiff' r).continuousAt.div continuousAt_id hr.ne').continuousWithinAt
    · intro r hr
      exact ((hdiff' r).fun_div (differentiableAt_id) (show r ≠ 0 from (show 0 < r from interior_subset hr).ne')).differentiableWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hr0 : 0 < r := hr
      have hdv := ((hdiff' r).hasDerivAt.fun_div (hasDerivAt_id r) hr0.ne').deriv
      simp only [id_eq] at hdv
      rw [hdv]
      simp only [mul_one]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have hh := hbound r hr0
      have h2 := hEq r hr0
      have h3 : L r * r = deriv (deriv F) r * r + deriv F r := by
        rw [h2, add_mul, div_mul_cancel₀ _ hr0.ne']
      linarith
  let G (s : ℝ) := F (Real.sqrt s)
  have hG (s : ℝ) (hs : 0 < s) :
      HasDerivAt G (deriv F (Real.sqrt s) / (2 * Real.sqrt s)) s := by
    have h := (hdiff (Real.sqrt s)).hasDerivAt.comp s (Real.hasDerivAt_sqrt hs.ne')
    have he : deriv F (Real.sqrt s) * (1 / (2 * Real.sqrt s)) =
        deriv F (Real.sqrt s) / (2 * Real.sqrt s) := by ring
    rw [he] at h
    simpa only [G,Function.comp_def] using h
  apply AntitoneOn.concaveOn_of_deriv (f := G)
  · exact convex_Ici _
  · exact (hF.continuous.comp Real.continuous_sqrt).continuousOn
  · intro s hs
    rw [interior_Ici] at hs
    exact (hG s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [(hG s hs).deriv, (hG t ht).deriv]
    have h := hmono (show Real.sqrt s ∈ Ioi 0 from mem_Ioi.mpr (Real.sqrt_pos.2 hs)) (show Real.sqrt t ∈ Ioi 0 from mem_Ioi.mpr (Real.sqrt_pos.2 ht)) (Real.sqrt_le_sqrt hst)
    rw [show deriv F (Real.sqrt s) / (2 * Real.sqrt s) = (deriv F (Real.sqrt s) / Real.sqrt s)/2 by ring,
      show deriv F (Real.sqrt t) / (2 * Real.sqrt t) = (deriv F (Real.sqrt t) / Real.sqrt t)/2 by ring]
    linarith

#print axioms planar_radial_squared_profile_concave
end ConvexDistancePolar
