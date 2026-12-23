/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal

namespace VarianceRadialCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem squared_radius_second_direction (φ : ℝ → ℝ) (hφ : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s)
    (x v : E) :
    iteratedFDeriv ℝ 2 (fun z : E => φ (‖z‖^2)) x ![v,v] =
      iteratedDeriv 2 φ (‖x‖^2) * (2 * ⟪x,v⟫)^2 +
        deriv φ (‖x‖^2) * (2 * ‖v‖^2) := by
  let f (z : E) := φ (‖z‖^2)
  let F (z : E) := f (z+x)
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let q (t : ℝ) := ‖x‖^2 + 2*t*⟪x,v⟫ + t^2*‖v‖^2
  have hf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun z =>
    (hφ _ (sq_nonneg ‖z‖)).comp z (contDiff_norm_sq ℝ).contDiffAt
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hEq : φ ∘ q = F ∘ L := by
    funext t
    change φ (q t) = φ (‖L t+x‖^2)
    congr 1
    rw [add_comm (L t) x, norm_add_sq_real]
    simp [L, q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hline : iteratedDeriv 2 (φ ∘ q) 0 = iteratedFDeriv ℝ 2 f x ![v,v] := by
    rw [hEq, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF 0 le_rfl]
    simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 2 (fun z : E => f (z+x)) 0 (fun _ => L 1) = _
    rw [iteratedFDeriv_comp_add_right 2 x 0, zero_add]
    have he : (fun _ : Fin 2 => L 1) = ![v,v] := by
      ext i
      fin_cases i <;> simp [L]
    rw [he]
  have hqDer (t : ℝ) : HasDerivAt q (2*⟪x,v⟫ + 2*t*‖v‖^2) t := by
    unfold q
    convert ((hasDerivAt_const t (‖x‖^2)).add
      (((hasDerivAt_id t).const_mul 2).mul_const ⟪x,v⟫)).add
      (((hasDerivAt_id t).pow 2).mul_const (‖v‖^2)) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  have h'q : deriv q = fun t => 2*⟪x,v⟫ + 2*t*‖v‖^2 :=
    funext fun t => (hqDer t).deriv
  have h''q : iteratedDeriv 2 q 0 = 2*‖v‖^2 := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h'q]
    rw [deriv_const_add, deriv_mul_const_field, deriv_const_mul_id]
  rw [← hline, iteratedDeriv_comp_two (hφ _ (by simp [q])) hq.contDiffAt, h'q, h''q]
  simp [q]

theorem laplacian_squared_radius (φ : ℝ → ℝ) (hφ : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s) (x : E) :
    (Δ (fun z : E => φ (‖z‖^2))) x =
      4 * ‖x‖^2 * iteratedDeriv 2 φ (‖x‖^2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv φ (‖x‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 (fun z : E => φ (‖z‖^2)) x ![b i,b i]) = _
  simp_rw [squared_radius_second_direction φ hφ, b.orthonormal.norm_eq_one]
  calc
    _ = ∑ i, ((4 * iteratedDeriv 2 φ (‖x‖^2)) * ⟪x, b i⟫^2 +
        2 * deriv φ (‖x‖^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x]
      simp
      ring
theorem rpow_sub_one_mul_of_pos (s k : ℝ) (hs : 0 < s) :
    s^(k-1)*s = s^k := by
  calc
    _ = s^(k-1)*s^(1:ℝ) := by rw [Real.rpow_one]
    _ = s^(k-1+1) := (Real.rpow_add hs _ _).symm
    _ = _ := by congr 1; ring
section SmoothKernel

open scoped Topology
open Set Filter

noncomputable def radialPower (ε p : ℝ) (x : E) : ℝ :=
  (‖x‖^2 + ε)^p

theorem shifted_power_deriv (ε p s : ℝ) (hs : 0 < s+ε) :
    HasDerivAt (fun t : ℝ => (t+ε)^p) (p*(s+ε)^(p-1)) s := by
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id s).add_const ε).rpow_const (p := p) (Or.inl (show s+ε ≠ 0 from hs.ne')))

theorem shifted_power_second (ε p s : ℝ) (hs : 0 < s+ε) :
    iteratedDeriv 2 (fun t : ℝ => (t+ε)^p) s = p*(p-1)*(s+ε)^(p-2) := by
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
  have hEq : deriv (fun t : ℝ => (t+ε)^p) =ᶠ[𝓝 s] fun t => p*(t+ε)^(p-1) := by
    filter_upwards [Ioi_mem_nhds (show -ε < s by linarith)] with t ht
    exact (shifted_power_deriv ε p t (by linarith [mem_Ioi.mp ht])).deriv
  have h' := (shifted_power_deriv ε (p-1) s hs).const_mul p
  rw [show p-1-1 = p-2 by ring] at h'
  rw [← mul_assoc] at h'
  exact (h'.congr_of_eventuallyEq hEq).deriv

omit [FiniteDimensional ℝ E] in
theorem radialPower_smooth (ε p : ℝ) (he : 0 < ε) : ContDiff ℝ 2 (radialPower (E := E) ε p) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  exact (contDiff_norm_sq ℝ |>.contDiffAt.add contDiffAt_const).rpow_const_of_ne
    (by positivity)

theorem laplacian_radialPower (ε p : ℝ) (he : 0 < ε) :
    Δ (radialPower (E := E) ε p) =
      (2*p*((Module.finrank ℝ E : ℝ)+2*p-2)) • radialPower ε (p-1) -
        (4*p*(p-1)*ε) • radialPower ε (p-2) := by
  funext x
  let s := ‖x‖^2
  have hs : 0 < s+ε := by unfold s; positivity
  change (Δ (fun y : E => (‖y‖^2 + ε)^p)) x =
      (2*p*((Module.finrank ℝ E : ℝ)+2*p-2))*(s+ε)^(p-1) -
        (4*p*(p-1)*ε)*(s+ε)^(p-2)
  rw [laplacian_squared_radius (fun t : ℝ => (t+ε)^p) (by
    intro t ht
    exact (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (by positivity))]
  change 4*s*iteratedDeriv 2 (fun t : ℝ => (t+ε)^p) s +
    2*(Module.finrank ℝ E : ℝ)*deriv (fun t : ℝ => (t+ε)^p) s = _
  rw [shifted_power_second ε p s hs, (shifted_power_deriv ε p s hs).deriv]
  have hpow : (s+ε)^(p-2)*(s+ε) = (s+ε)^(p-1) := by
    convert rpow_sub_one_mul_of_pos (s+ε) (p-1) hs using 2
    ring
  rw [← hpow]
  ring

theorem laplacian_regularized_norm (ε : ℝ) (he : 0 < ε) :
    Δ (radialPower (E := E) ε (1/2)) =
      ((Module.finrank ℝ E : ℝ)-1) • radialPower ε (-1/2) + ε • radialPower ε (-3/2) := by
  rw [laplacian_radialPower _ _ he]
  norm_num
  -- All remaining differences are ring identities in the two scalar coefficients.
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  all_goals try ring
end SmoothKernel
section UniformDerivatives

open scoped RealInnerProductSpace

noncomputable def realInnerCLM : E →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => innerSL ℝ x
      map_add' := fun x y => map_add (innerSL ℝ) x y
      map_smul' := by
        intro a x
        simp } 1
    (fun x => by simp)

omit [FiniteDimensional ℝ E] in
theorem norm_realInnerCLM_le : ‖(realInnerCLM (E := E))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖innerSL ℝ x‖ ≤ 1*‖x‖
  simp

omit [FiniteDimensional ℝ E] in
theorem realInnerCLM_apply (x : E) : realInnerCLM x = innerSL ℝ x := rfl

noncomputable def grad (ε p : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (2*p*(‖x‖^2+ε)^(p-1)) • innerSL ℝ x

noncomputable def gradDer (ε p : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  (2*p*(‖x‖^2+ε)^(p-1)) • realInnerCLM +
    ((4*p*(p-1)*(‖x‖^2+ε)^(p-2)) • innerSL ℝ x).smulRight (innerSL ℝ x)

omit [FiniteDimensional ℝ E] in
theorem radialPower_hasFDerivAt (ε p : ℝ) (he : 0 < ε) (x : E) :
    HasFDerivAt (radialPower ε p) (grad ε p x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).rpow_const
    (p := p) (Or.inl (show ‖x‖^2+ε ≠ 0 by positivity))
  unfold grad radialPower
  have hc : 2*p*(‖x‖^2+ε)^(p-1) = (p*(‖x‖^2+ε)^(p-1))*2 := by ring
  rw [hc, ← smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  simpa only [Nat.cast_ofNat] using h

omit [FiniteDimensional ℝ E] in
theorem radialPower_grad_hasFDerivAt (ε p : ℝ) (he : 0 < ε) (x : E) :
    HasFDerivAt (grad ε p) (gradDer ε p x) x := by
  have hx := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const ε).rpow_const
    (p := p-1) (Or.inl (show ‖x‖^2+ε ≠ 0 by positivity))
  have hh := hx.const_smul (2*p)
  have heq : p-1-1=p-2 := by ring
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hh
  simp only [heq, Nat.cast_ofNat, smul_smul] at hh
  have ec :
      2*p * ((p-1)*(‖x‖^2+ε)^(p-2)*2) = 4*p*(p-1)*(‖x‖^2+ε)^(p-2) := by ring
  rw [ec] at hh
  exact hh.smul ((realInnerCLM (E := E)).hasFDerivAt)

omit [FiniteDimensional ℝ E] in
theorem radialPower_grad_uniform (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x : E) :
    ‖grad ε p x‖ ≤ |2*p| * ε^(p-1/2) := by
  let q := ‖x‖^2+ε
  have hq : 0 < q := by unfold q; positivity
  have hle : ε ≤ q := by unfold q; linarith [sq_nonneg ‖x‖]
  have hr : ‖x‖ ≤ q^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by unfold q; linarith)
  unfold grad
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hq.le _)]
  change |2*p| *q^(p-1)*‖x‖ ≤ _
  calc
    _ ≤ |2*p| *q^(p-1)*q^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _))
    _ = |2*p| *q^(p-1/2) := by
      rw [mul_assoc, ← Real.rpow_add hq]
      rw [show p-1+(1/2)=p-1/2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he hle (by linarith)) (abs_nonneg _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
omit [FiniteDimensional ℝ E] in
theorem radialPower_gradDer_pointwise (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x v : E) :
    ‖gradDer ε p x v‖ ≤ ((|2*p|+|4*p*(p-1)|)*ε^(p-1))*‖v‖ := by
  let q := ‖x‖^2+ε
  have hq : 0 < q := by unfold q; positivity
  have hle : ε ≤ q := by unfold q; linarith [sq_nonneg ‖x‖]
  have hqpow := Real.rpow_le_rpow_of_nonpos he hle (show p-1 ≤ 0 by linarith)
  have hxx : ‖x‖*‖x‖ ≤ q := by unfold q; nlinarith
  have hs : q^(p-2)*q = q^(p-1) := by
    convert rpow_sub_one_mul_of_pos q (p-1) hq using 2
    ring
  unfold gradDer
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, realInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
  calc
    _ ≤ ‖(2*p*(‖x‖^2+ε)^(p-1)) • innerSL ℝ v‖ +
        ‖((4*p*(p-1)*(‖x‖^2+ε)^(p-2)) * inner ℝ x v) • innerSL ℝ x‖ := norm_add_le _ _
    _ = (|2*p| *q^(p-1))*‖v‖ + (|4*p*(p-1)| *q^(p-2))*|inner ℝ x v| *‖x‖ := by
      simp only [q, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hq.le (p-1)),
        abs_of_nonneg (Real.rpow_nonneg hq.le (p-2))]
    _ ≤ (|2*p| *q^(p-1))*‖v‖ + (|4*p*(p-1)| *q^(p-2))*(‖x‖*‖v‖)*‖x‖ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _))) (norm_nonneg _))
    _ = ((|2*p| *q^(p-1))+(|4*p*(p-1)| *q^(p-2))*(‖x‖*‖x‖))*‖v‖ := by ring
    _ ≤ ((|2*p| *q^(p-1))+(|4*p*(p-1)| *q^(p-2))*q)*‖v‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxx
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hq.le _)))) (norm_nonneg _)
    _ = (|2*p|+|4*p*(p-1)|)*q^(p-1)*‖v‖ := by
      rw [mul_assoc (|4*p*(p-1)|), hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqpow (add_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem radialPower_gradDer_uniform (ε p : ℝ) (he : 0 < ε) (hp : p ≤ 1/2) (x : E) :
    ‖gradDer ε p x‖ ≤ (|2*p|+|4*p*(p-1)|)*ε^(p-1) := by
  exact ContinuousLinearMap.opNorm_le_bound (gradDer ε p x) (by positivity)
    (radialPower_gradDer_pointwise ε p he hp x)

end UniformDerivatives


omit [FiniteDimensional ℝ E] in
theorem squared_radius_second_direction_at (f : E → ℝ) (hf : ContDiff ℝ 2 f) (φ : ℝ → ℝ)
    (hEq : ∀ z, f z = φ (‖z‖^2)) (x v : E) (hφ : ContDiffAt ℝ 2 φ (‖x‖^2)) :
    iteratedFDeriv ℝ 2 f x ![v,v] =
      iteratedDeriv 2 φ (‖x‖^2) * (2 * ⟪x,v⟫)^2 +
        deriv φ (‖x‖^2) * (2 * ‖v‖^2) := by
  let F (z : E) := f (z+x)
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let q (t : ℝ) := ‖x‖^2 + 2*t*⟪x,v⟫ + t^2*‖v‖^2
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.add contDiff_const)
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hEq : φ ∘ q = F ∘ L := by
    funext t
    change φ (q t) = f (L t+x)
    rw [hEq]
    congr 1
    rw [add_comm (L t) x, norm_add_sq_real]
    simp [L, q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hline : iteratedDeriv 2 (φ ∘ q) 0 = iteratedFDeriv ℝ 2 f x ![v,v] := by
    rw [hEq, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF 0 le_rfl]
    simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 2 (fun z : E => f (z+x)) 0 (fun _ => L 1) = _
    rw [iteratedFDeriv_comp_add_right 2 x 0, zero_add]
    have he : (fun _ : Fin 2 => L 1) = ![v,v] := by
      ext i
      fin_cases i <;> simp [L]
    rw [he]
  have hqDer (t : ℝ) : HasDerivAt q (2*⟪x,v⟫ + 2*t*‖v‖^2) t := by
    unfold q
    convert ((hasDerivAt_const t (‖x‖^2)).add
      (((hasDerivAt_id t).const_mul 2).mul_const ⟪x,v⟫)).add
      (((hasDerivAt_id t).pow 2).mul_const (‖v‖^2)) using 1
    all_goals first | rfl | (simp only [id_eq]; ring)
  have h'q : deriv q = fun t => 2*⟪x,v⟫ + 2*t*‖v‖^2 :=
    funext fun t => (hqDer t).deriv
  have h''q : iteratedDeriv 2 q 0 = 2*‖v‖^2 := by
    rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one, h'q]
    rw [deriv_const_add, deriv_mul_const_field, deriv_const_mul_id]
  rw [← hline, iteratedDeriv_comp_two (by simpa [q] using hφ) hq.contDiffAt, h'q, h''q]
  simp [q]

theorem laplacian_squared_radius_at (f : E → ℝ) (hf : ContDiff ℝ 2 f) (φ : ℝ → ℝ)
    (hEq : ∀ z, f z = φ (‖z‖^2)) (x : E) (hφ : ContDiffAt ℝ 2 φ (‖x‖^2)) :
    (Δ f) x =
      4 * ‖x‖^2 * iteratedDeriv 2 φ (‖x‖^2) +
        2 * (Module.finrank ℝ E : ℝ) * deriv φ (‖x‖^2) := by
  let b := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 f x ![b i,b i]) = _
  simp_rw [squared_radius_second_direction_at f hf φ hEq x _ hφ, b.orthonormal.norm_eq_one]
  calc
    _ = ∑ i, ((4 * iteratedDeriv 2 φ (‖x‖^2)) * ⟪x, b i⟫^2 +
        2 * deriv φ (‖x‖^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_sq_inner_left x]
      simp
      ring

open Set
theorem laplacian_radial_restriction (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (e : E) (he : ‖e‖ = 1) (hrd : ∀ x : E, f x = f (‖x‖ • e))
    (r : ℝ) (hr : 0 < r) :
    (Δ f) (r • e) = deriv (deriv (fun t : ℝ => f (t • e))) r +
      ((Module.finrank ℝ E : ℝ)-1)/r*deriv (fun t : ℝ => f (t • e)) r := by
  let F (t : ℝ) := f (t • e)
  let φ (s : ℝ) := F (Real.sqrt s)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.smul contDiff_const)
  have hnorm : ‖r • e‖ = r := by simp [norm_smul, he, abs_of_pos hr]
  have hEq (x : E) : f x = φ (‖x‖^2) := by
    rw [hrd x]
    simp [φ, F, Real.sqrt_sq (norm_nonneg x)]
  have hφ : ContDiffAt ℝ 2 φ (r^2) :=
    (hF.contDiffAt).comp _ (Real.contDiffAt_sqrt (by positivity : r^2 ≠ 0))
  have hΔ := laplacian_squared_radius_at f hf φ hEq (r • e) (by simpa [hnorm] using hφ)
  rw [hnorm] at hΔ
  have hSq : ContDiffAt ℝ 2 (fun t : ℝ => t^2) r := (contDiff_id.pow 2).contDiffAt
  have hEq' : F =ᶠ[𝓝 r] φ ∘ (fun t : ℝ => t^2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp [φ, Real.sqrt_sq (le_of_lt (mem_Ioi.mp ht))]
  have hD1t (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    change HasDerivAt (fun x : ℝ => x*x) (1*t+t*1) t at h
    simpa only [pow_two, one_mul, mul_one, two_mul] using h
  have hD1s := hφ.differentiableAt (by norm_num)
  have hD1 : deriv F r = deriv φ (r^2)*(2*r) := by
    have h := hD1s.hasDerivAt.comp (h := fun t : ℝ => t^2) r (hD1t r)
    exact (h.congr_of_eventuallyEq hEq').deriv
  have hD2 : deriv (deriv F) r =
      iteratedDeriv 2 φ (r^2)*(2*r)^2 + deriv φ (r^2)*2 := by
    have h := iteratedDeriv_comp_two (f := fun t : ℝ => t^2) hφ hSq
    have hd : deriv (fun t : ℝ => t^2) r = 2*r := by
      exact (hD1t r).deriv
    have hd' : iteratedDeriv 2 (fun t : ℝ => t^2) r = 2 := by
      rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
      have hdall : deriv (fun t : ℝ => t^2) = fun t => 2*t := by
        funext t
        exact (hD1t t).deriv
      rw [hdall, deriv_const_mul_id]
    rw [hd,hd'] at h
    rwa [← Filter.EventuallyEq.iteratedDeriv_eq 2 hEq', show iteratedDeriv 2 F r = deriv (deriv F) r by
      rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]] at h
  change _ = deriv (deriv F) r + _ * deriv F r
  rw [hD1,hD2,hΔ]
  field_simp
  ring
end VarianceRadialCalculus
#print axioms VarianceRadialCalculus.laplacian_regularized_norm
#print axioms VarianceRadialCalculus.laplacian_radial_restriction
#print axioms VarianceRadialCalculus.radialPower_grad_uniform
#print axioms VarianceRadialCalculus.radialPower_gradDer_uniform
