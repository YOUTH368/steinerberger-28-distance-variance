/- SPDX-License-Identifier: MIT -/
import PlanarRegularizedKernelAverageNarrow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
set_option warningAsError true

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal

namespace VarianceRadialCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section Scalar
open Set

noncomputable def radialOp (d : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  4*s*deriv (deriv f) s + 2*d*deriv f s

theorem scalar_nonpos_of_weighted_deriv {T k : ℝ} (hk : 0 < k) (f : ℝ → ℝ)
    (hC : ContinuousOn f (Icc 0 T))
    (hW : ∀ s : ℝ, 0 < s → s < T →
      ∃ m ≤ 0, HasDerivAt (fun t => t^k * f t) m s) :
    ∀ s : ℝ, 0 < s → s ≤ T → f s ≤ 0 := by
  let w (t : ℝ) := t^k*f t
  have hwC : ContinuousOn w (Icc 0 T) := (Real.continuous_rpow_const hk.le).continuousOn.mul hC
  have hwA : AntitoneOn w (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hwC
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨m,_,hm⟩ := hW s hs.1 hs.2
      exact hm.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨m,hm₁,hm₂⟩ := hW s hs.1 hs.2
      rwa [hm₂.deriv]
  intro s hs hsT
  have h := hwA ⟨le_rfl, hs.le.trans hsT⟩ ⟨hs.le,hsT⟩ hs.le
  change s^k*f s ≤ (0:ℝ)^k*f 0 at h
  rw [Real.zero_rpow hk.ne', zero_mul] at h
  by_contra! hpos
  exact (not_le_of_gt (mul_pos (Real.rpow_pos_of_pos hs _) hpos)) h

theorem deriv_nonpos_of_radialOp {d T : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (hc : ContinuousOn (deriv f) (Icc 0 T))
    (hD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv f) s)
    (hop : ∀ s : ℝ, 0 < s → s < T → radialOp d f s ≤ 0) :
    ∀ s : ℝ, 0 < s → s ≤ T → deriv f s ≤ 0 := by
  apply scalar_nonpos_of_weighted_deriv (k := d/2) (by positivity) (deriv f) hc
  intro s hs hsT
  let k := d/2
  let a := s^(k-1)/4
  have hp : HasDerivAt (fun t : ℝ => t^k) (k*s^(k-1)) s := by
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id s).rpow_const (p := k) (Or.inl (show s ≠ 0 from hs.ne')))
  refine ⟨a*radialOp d f s, mul_nonpos_of_nonneg_of_nonpos (by
    unfold a; positivity) (hop s hs hsT), ?_⟩
  have hCoeff : a * radialOp d f s = k*s^(k-1)*deriv f s + s^k * deriv (deriv f) s := by
    have hs' := rpow_sub_one_mul_of_pos s k hs
    unfold a radialOp
    rw [← hs']
    unfold k
    ring
  rw [hCoeff]
  exact hp.mul (hD s hs hsT).hasDerivAt

theorem concave_of_twice_radialOp_nonpos {d T : ℝ} (hd : 0 < d) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 T))
    (hD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ f s)
    (hcD : ContinuousOn (deriv f) (Icc 0 T))
    (hDD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv f) s)
    (hgC : ContinuousOn (radialOp d f) (Icc 0 T))
    (hgD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (radialOp d f) s)
    (hgCD : ContinuousOn (deriv (radialOp d f)) (Icc 0 T))
    (hgDD : ∀ s : ℝ, 0 < s → s < T → DifferentiableAt ℝ (deriv (radialOp d f)) s)
    (hneg : ∀ s : ℝ, 0 < s → s < T → radialOp d (radialOp d f) s ≤ 0) :
    ConcaveOn ℝ (Icc 0 T) f := by
  let k := d/2
  let g := radialOp d f
  let H (s : ℝ) := g s - 2*d*deriv f s
  have hH (s : ℝ) : H s = 4*s*deriv (deriv f) s := by
    unfold H g radialOp
    ring
  have hgneg := deriv_nonpos_of_radialOp hd g hgCD hgDD hneg
  have hHn : ∀ s : ℝ, 0 < s → s ≤ T → H s ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := k) (by unfold k; positivity)
      H (hgC.sub (continuousOn_const.mul hcD))
    intro s hs hsT
    have hp : HasDerivAt (fun t : ℝ => t^k) (k*s^(k-1)) s := by
      simpa only [one_mul, id_eq] using
        ((hasDerivAt_id s).rpow_const (p := k) (Or.inl (show s ≠ 0 from hs.ne')))
    have hH' := (hgD s hs hsT).hasDerivAt.sub ((hDD s hs hsT).hasDerivAt.const_mul (2*d))
    refine ⟨s^k*deriv g s, mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg hs.le _) (hgneg s hs hsT.le), ?_⟩
    have hCoeff : s^k*deriv g s =
        k*s^(k-1)*H s + s^k*(deriv g s - 2*d*deriv (deriv f) s) := by
      rw [hH, ← rpow_sub_one_mul_of_pos s k hs]
      unfold k
      ring
    rw [hCoeff]
    exact hp.mul hH'
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) hc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hD s hs.1 hs.2).differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hDD s hs.1 hs.2).differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hn := hHn s hs.1 hs.2.le
    rw [hH] at hn
    change deriv (deriv f) s ≤ 0
    by_contra! hh
    exact not_lt_of_ge hn (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hs.1) hh)

end Scalar
section SmoothKernel

open scoped Topology
open Set Filter

theorem laplacian_squared_regularized_norm_exact (ε : ℝ) (he : 0 < ε) (x : E) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x =
      -((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
        (‖x‖^2+ε)^(-3/2:ℝ) -
      6*((Module.finrank ℝ E : ℝ)-3)*ε * (‖x‖^2+ε)^(-5/2:ℝ) -
      15*ε^2*(‖x‖^2+ε)^(-7/2:ℝ) := by
  rw [laplacian_regularized_norm ε he]
  let a := (Module.finrank ℝ E : ℝ)-1
  let U := radialPower (E := E) ε (-1/2)
  let W := radialPower (E := E) ε (-3/2)
  have hu : ContDiffAt ℝ 2 U x := (radialPower_smooth ε (-1/2) he).contDiffAt
  have hw : ContDiffAt ℝ 2 W x := (radialPower_smooth ε (-3/2) he).contDiffAt
  have h₁ : ContDiffAt ℝ 2 (a • U) x := hu.const_smul a
  have h₂ : ContDiffAt ℝ 2 (ε • W) x := hw.const_smul ε
  change Δ (a • U + ε • W) x = _
  rw [h₁.laplacian_add h₂, InnerProductSpace.laplacian_smul a hu,
    InnerProductSpace.laplacian_smul ε hw]
  unfold U W a
  rw [laplacian_radialPower _ _ he, laplacian_radialPower _ _ he]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, radialPower]
  norm_num
  ring

theorem laplacian_squared_regularized_norm_nonpos (ε : ℝ) (he : 0 < ε)
    (hd : 3 ≤ Module.finrank ℝ E) (x : E) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x ≤ 0 := by
  rw [laplacian_squared_regularized_norm_exact ε he x]
  have hd' : (3:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ ((Module.finrank ℝ E : ℝ)-1) := by linarith
  have h₁ : 0 ≤ ((Module.finrank ℝ E : ℝ)-3) := by linarith
  have hp (q : ℝ) : 0 ≤ (‖x‖^2 + ε)^q := Real.rpow_nonneg (by positivity) _
  nlinarith only [mul_nonneg (mul_nonneg h₀ h₁) (hp (-3/2)),
    mul_nonneg (mul_nonneg h₁ he.le) (hp (-5/2)),
    mul_nonneg (sq_nonneg ε) (hp (-7/2))]


theorem laplacian_squared_regularized_norm_uniform_negative (ε : ℝ) (he : 0 < ε)
    (he₁ : ε ≤ 1) (hd : 4 ≤ Module.finrank ℝ E) (R : ℝ) (x : E)
    (hx : ‖x‖ ≤ R) :
    (Δ (Δ (radialPower (E := E) ε (1/2)))) x ≤
      -((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
        (R^2+1)^(-3/2:ℝ) := by
  rw [laplacian_squared_regularized_norm_exact ε he x]
  have hd' : (4:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ ((Module.finrank ℝ E : ℝ)-1) := by linarith
  have h₁ : 0 ≤ ((Module.finrank ℝ E : ℝ)-3) := by linarith
  have hr : ‖x‖^2 + ε ≤ R^2 + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ R+‖x‖ by
      linarith [norm_nonneg x])]
  have hp := Real.rpow_le_rpow_of_nonpos (show 0 < ‖x‖^2+ε by positivity) hr
    (show (-3/2:ℝ) ≤ 0 by norm_num)
  have hpa := mul_le_mul_of_nonneg_left hp (mul_nonneg h₀ h₁)
  have hpb := mul_nonneg (mul_nonneg h₁ he.le)
    (Real.rpow_nonneg (show 0 ≤ ‖x‖^2+ε by positivity) (-5/2))
  have hpc := mul_nonneg (sq_nonneg ε)
    (Real.rpow_nonneg (show 0 ≤ ‖x‖^2+ε by positivity) (-7/2))
  nlinarith only [hpa,hpb,hpc]

open MeasureTheory in
omit [FiniteDimensional ℝ E] in
theorem integrable_negative_radial_translate [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (p : ℝ) (hp : p ≤ 0) (x : E) :
    Integrable (fun y => radialPower ε p (x-y)) μ := by
  apply (integrable_const (ε^p)).mono'
    (((radialPower_smooth ε p he).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (by
    intro y
    change ‖(‖x-y‖^2+ε)^p‖ ≤ ε^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos he (by linarith [sq_nonneg ‖x-y‖]) hp)

open MeasureTheory in
theorem integrated_regularized_bilaplacian_negative [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hd : 4 ≤ Module.finrank ℝ E) (x : E) (R S : ℝ) (hx : ‖x‖ ≤ R)
    (hMass : 0 < μ (Metric.closedBall 0 S)) :
    (∫ y, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ∂μ) < 0 := by
  let C := ((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
    ((R+S)^2+1)^(-3/2:ℝ)
  let B := Metric.closedBall (0:E) S
  have hd' : (4:ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have hC : 0 < C := by
    unfold C
    exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
  have hIntegrable : Integrable (fun y => (Δ (Δ
      (radialPower (E := E) ε (1/2)))) (x-y)) μ := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ E : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hl : ∀ y : E, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ≤
      B.indicator (fun _ => -C) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hy' : ‖y‖ ≤ S := by
        change dist y 0 ≤ S at hy
        rwa [dist_zero_right] at hy
      have hz : ‖x-y‖ ≤ R+S := (norm_sub_le x y).trans (add_le_add hx hy')
      convert laplacian_squared_regularized_norm_uniform_negative ε he he₁ hd (R+S) (x-y) hz using 1
      unfold C
      ring
    · rw [indicator_of_notMem hy]
      exact laplacian_squared_regularized_norm_nonpos ε he (by omega) _
  have hI := integral_mono hIntegrable ((integrable_const (-C)).indicator measurableSet_closedBall) hl
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at hI
  have hPositive : 0 < μ.real B := ENNReal.toReal_pos hMass.ne' (measure_ne_top μ _)
  exact hI.trans_lt (by
    change μ.real B * -C < 0
    exact mul_neg_of_pos_of_neg hPositive (neg_neg_of_pos hC))

theorem integrated_regularized_bilaplacian_uniform_bound [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hd : 4 ≤ Module.finrank ℝ E) (x : E) (R S : ℝ) (hx : ‖x‖ ≤ R) :
    (∫ y, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ∂μ) ≤ μ.real (Metric.closedBall (0:E) S) *
      (-(((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
      ((R+S)^2+1)^(-3/2:ℝ))) := by
  let C := ((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3) *
    ((R+S)^2+1)^(-3/2:ℝ)
  let B := Metric.closedBall (0:E) S
  have hIntegrable : Integrable (fun y => (Δ (Δ
      (radialPower (E := E) ε (1/2)))) (x-y)) μ := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ E : ℝ)-1)*((Module.finrank ℝ E : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ E : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hl : ∀ y : E, (Δ (Δ (radialPower (E := E) ε (1/2)))) (x-y) ≤
      B.indicator (fun _ => -C) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hy' : ‖y‖ ≤ S := by
        change dist y 0 ≤ S at hy
        rwa [dist_zero_right] at hy
      have hz : ‖x-y‖ ≤ R+S := (norm_sub_le x y).trans (add_le_add hx hy')
      convert laplacian_squared_regularized_norm_uniform_negative ε he he₁ hd (R+S) (x-y) hz using 1
      unfold C
      ring
    · rw [indicator_of_notMem hy]
      exact laplacian_squared_regularized_norm_nonpos ε he (by omega) _
  have hI := integral_mono hIntegrable ((integrable_const (-C)).indicator measurableSet_closedBall) hl
  rw [integral_indicator measurableSet_closedBall, setIntegral_const] at hI
  exact hI

end SmoothKernel
section Radius
open Set

theorem concave_sqrt_composition_of_radial_equations {d T : ℝ} (hd : 1 < d)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hEq : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      g r = deriv (deriv f) r + (d-1)/r * deriv f r)
    (hNeg : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      deriv (deriv g) r + (d-1)/r * deriv g r ≤ 0) :
    ConcaveOn ℝ (Icc 0 T) (fun s => f (Real.sqrt s)) := by
  let S := Real.sqrt T
  have hDf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDDf : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hDg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDDg : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hPow (k r : ℝ) (hr : 0 < r) : HasDerivAt (fun t : ℝ => t^k) (k*r^(k-1)) r := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id r).rpow_const (p:=k) (Or.inl hr.ne')
  have hG : ∀ r : ℝ, 0 < r → r ≤ S → deriv g r ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := d-1) (by linarith) (deriv g)
      (hDDg.continuous.continuousOn)
    intro r hr hrS
    have h := (hPow (d-1) r hr).mul (hDDg r).hasDerivAt
    refine ⟨r^(d-1)*(deriv (deriv g) r + (d-1)/r*deriv g r),
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr.le _) (hNeg r hr hrS), ?_⟩
    have heq : r^(d-1)*(deriv (deriv g) r + (d-1)/r*deriv g r) =
        (d-1)*r^(d-1-1)*deriv g r + r^(d-1)*deriv (deriv g) r := by
      have hp := rpow_sub_one_mul_of_pos r (d-1) hr
      rw [← hp]
      field_simp
      ring
    rw [heq]
    exact h
  let w (r : ℝ) := r^d*g r - d*(r^(d-1)*deriv f r)
  have hWC : Continuous w := ((Real.continuous_rpow_const (by linarith : 0 ≤ d)).mul
    hg.continuous).sub (continuous_const.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ d-1)).mul hDDf.continuous))
  have hWd (r : ℝ) (hr : 0 < r) (hrS : r < S) :
      HasDerivAt w (r^d*deriv g r) r := by
    have h := ((hPow d r hr).mul (hDg r).hasDerivAt).sub
      (((hPow (d-1) r hr).mul (hDDf r).hasDerivAt).const_mul d)
    have heq : r^d*deriv g r = d*r^(d-1)*g r + r^d*deriv g r -
        d*((d-1)*r^(d-1-1)*deriv f r + r^(d-1)*deriv (deriv f) r) := by
      rw [hEq r hr hrS]
      have hp := rpow_sub_one_mul_of_pos r (d-1) hr
      rw [← hp]
      field_simp
      ring
    rw [heq]
    exact h
  have hWA : AntitoneOn w (Icc 0 S) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hWC.continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      exact (hWd r hr.1 hr.2).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hWd r hr.1 hr.2).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr.1.le _) (hG r hr.1 hr.2.le)
  have hz : w 0 = 0 := by
    dsimp [w]
    rw [Real.zero_rpow (by linarith : d ≠ 0),
      Real.zero_rpow (by linarith : d-1 ≠ 0)]
    ring
  have hSign (r : ℝ) (hr : 0 < r) (hrS : r < S) :
      r*deriv (deriv f) r - deriv f r ≤ 0 := by
    have hn := hWA ⟨le_rfl, hr.le.trans hrS.le⟩ ⟨hr.le,hrS.le⟩ hr.le
    rw [hz] at hn
    have he : w r = r^(d-1)*(r*deriv (deriv f) r - deriv f r) := by
      unfold w
      rw [← rpow_sub_one_mul_of_pos r d hr, hEq r hr hrS]
      field_simp
      ring
    have hp := Real.rpow_pos_of_pos hr (d-1)
    rw [he] at hn
    exact nonpos_of_mul_nonpos_right hn hp
  let F (s : ℝ) := f (Real.sqrt s)
  have hF (s : ℝ) (hs : 0 < s) :
      HasDerivAt F (deriv f (Real.sqrt s)/(2*Real.sqrt s)) s := by
    have h := (hDf (Real.sqrt s)).hasDerivAt.comp s (Real.hasDerivAt_sqrt hs.ne')
    rw [div_eq_mul_inv]
    simpa [F, Function.comp_def, one_div, div_eq_mul_inv] using h
  have hF' (s : ℝ) (hs : 0 < s) : HasDerivAt (deriv F)
      ((Real.sqrt s * deriv (deriv f) (Real.sqrt s) - deriv f (Real.sqrt s)) /
        (4*(Real.sqrt s)^3)) s := by
    have hE : deriv F =ᶠ[𝓝 s] (fun t => deriv f (Real.sqrt t)/(2*Real.sqrt t)) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (hF t ht).deriv
    have ht := Real.hasDerivAt_sqrt hs.ne'
    have hp : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    have h := ((hDDf (Real.sqrt s)).hasDerivAt.comp s ht).div (ht.const_mul 2)
      (show 2*Real.sqrt s ≠ 0 by positivity)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hE
    have heq : (Real.sqrt s * deriv (deriv f) (Real.sqrt s) - deriv f (Real.sqrt s)) /
        (4*(Real.sqrt s)^3) =
      (deriv (deriv f) (Real.sqrt s)*(1/(2*Real.sqrt s))*(2*Real.sqrt s) -
          deriv f (Real.sqrt s)*(2*(1/(2*Real.sqrt s))))/(2*Real.sqrt s)^2 := by
      field_simp
      ring
    rw [heq]
    exact h
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    (hf.continuous.comp Real.continuous_sqrt).continuousOn
  · intro s hs
    rw [interior_Icc] at hs
    exact (hF s hs.1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact (hF' s hs.1).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    change deriv (deriv F) s ≤ 0
    rw [(hF' s hs.1).deriv]
    have rpos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs.1
    have rlt : Real.sqrt s < S := Real.sqrt_lt_sqrt hs.1.le hs.2
    exact div_nonpos_of_nonpos_of_nonneg (hSign _ rpos rlt) (by positivity)

theorem concave_with_quadratic_correction {d T c : ℝ} (hd : 1 < d)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hEq : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      g r = deriv (deriv f) r + (d-1)/r * deriv f r)
    (hNeg : ∀ r : ℝ, 0 < r → r < Real.sqrt T →
      deriv (deriv g) r + (d-1)/r * deriv g r ≤ -8*d*(d+2)*c) :
    ConcaveOn ℝ (Icc 0 T) (fun s => f (Real.sqrt s) + c*s^2) := by
  let F (r : ℝ) := f r+c*r^4
  let G (r : ℝ) := g r+(4*c*(d+2))*r^2
  have hF : ContDiff ℝ 2 F := hf.add (contDiff_const.mul (contDiff_id.pow 4))
  have hG : ContDiff ℝ 2 G := hg.add (contDiff_const.mul (contDiff_id.pow 2))
  have hdF : deriv F = fun r => deriv f r + 4*c*r^3 := by
    funext r
    convert (((hf.differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 4).const_mul c)).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hddF : deriv (deriv F) = fun r => deriv (deriv f) r + 12*c*r^2 := by
    rw [hdF]
    funext r
    convert ((((hf.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 3).const_mul (4*c))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hdG : deriv G = fun r => deriv g r + 8*c*(d+2)*r := by
    funext r
    convert (((hg.differentiable (by norm_num) r).hasDerivAt).add
      (((hasDerivAt_id r).pow 2).const_mul (4*c*(d+2)))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply]; try ring)
  have hddG : deriv (deriv G) = fun r => deriv (deriv g) r + 8*c*(d+2) := by
    rw [hdG]
    funext r
    convert ((((hg.deriv' (n := 1)).differentiable (by norm_num) r).hasDerivAt).add
      ((hasDerivAt_id r).const_mul (8*c*(d+2)))).deriv using 1
    all_goals first | rfl | (norm_num [F, G, id_eq, Pi.add_apply])
  have hhcont := concave_sqrt_composition_of_radial_equations hd F G hF hG (T:=T)
  have hh1 (r : ℝ) (hr : 0 < r) (hrT : r < Real.sqrt T) :
      G r = deriv (deriv F) r + (d-1)/r*deriv F r := by
    rw [hddF,hdF]
    unfold G
    rw [hEq r hr hrT]
    field_simp
    ring
  have hh2 (r : ℝ) (hr : 0 < r) (hrT : r < Real.sqrt T) :
      deriv (deriv G) r + (d-1)/r*deriv G r ≤ 0 := by
    rw [hddG,hdG]
    have hh : deriv (deriv g) r + 8*c*(d+2) + (d-1)/r*(deriv g r + 8*c*(d+2)*r) =
        deriv (deriv g) r + (d-1)/r*deriv g r + 8*d*(d+2)*c := by
      field_simp
      ring
    rw [hh]
    linarith [hNeg r hr hrT]
  apply (hhcont hh1 hh2).congr
  intro s hs
  unfold F
  have he := Real.sq_sqrt hs.1
  nlinarith only [congrArg (fun x => c*x^2) he]

end Radius

end VarianceRadialCalculus
namespace VarianceLocalConcavity

theorem strictConcaveOn_of_quadratic_corrections
    (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hlim : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hlocal : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ n, ConcaveOn ℝ (Icc 0 T) (fun x => F n x + c*x^2)) :
    StrictConcaveOn ℝ (Ici 0) f := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  let T := max x y + 1
  have hT : 0 < T := by
    have hh : x ≤ max x y := le_max_left _ _
    change 0 ≤ x at hx
    dsimp [T]
    linarith
  obtain ⟨c, hc, hconc⟩ := hlocal T hT
  have hxT : x ∈ Icc 0 T := ⟨hx, le_trans (le_max_left _ _) (by dsimp [T]; linarith)⟩
  have hyT : y ∈ Icc 0 T := ⟨hy, le_trans (le_max_right _ _) (by dsimp [T]; linarith)⟩
  have hzT : a • x + b • y ∈ Icc 0 T := (convex_Icc _ _) hxT hyT ha.le hb.le hab
  have hlim' (z : ℝ) (hz : 0 ≤ z) :
      Tendsto (fun n => F n z + c*z^2) atTop (𝓝 (f z + c*z^2)) :=
    (hlim z hz).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto (((hlim' x hx).const_smul a).add ((hlim' y hy).const_smul b))
    (hlim' (a • x + b • y) hzT.1)
      (Eventually.of_forall fun n => (hconc n).2 hxT hyT ha.le hb.le hab)
  have hsq : (a • x+b • y)^2 < a • x^2+b • y^2 :=
    (strictConvexOn_pow (n:=2) le_rfl).2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hle hsq ⊢
  nlinarith [mul_lt_mul_of_pos_left hsq hc]

end VarianceLocalConcavity
namespace VarianceRegularizedAverage

open MeasureTheory VarianceRadialCalculus VarianceKernelAverage
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasure μ]

theorem smul_pair_laplacian_average (ε p q a b : ℝ) (he : 0 < ε) (hp : p ≤ 0) (hq : q ≤ 0) :
    ContDiff ℝ 2 (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) ∧
    Δ (kernelAverage μ (a • radialPower ε p + b • radialPower ε q)) =
      kernelAverage μ (Δ (a • radialPower (E := E) ε p + b • radialPower ε q)) := by
  let U := radialPower (E := E) ε p
  let W := radialPower (E := E) ε q
  let g := a • U + b • W
  have hu : ContDiff ℝ 2 U := radialPower_smooth ε p he
  have hw : ContDiff ℝ 2 W := radialPower_smooth ε q he
  have hg : ContDiff ℝ 2 g := (hu.const_smul a).add (hw.const_smul b)
  have hgInt (x : E) : Integrable (fun y => g (x-y)) μ :=
    ((integrable_negative_radial_translate ε he p hp x).const_mul a).add
      ((integrable_negative_radial_translate ε he q hq x).const_mul b)
  have fderiv_g : fderiv ℝ g = a • grad (E := E) ε p + b • grad ε q := by
    funext x
    have hh : HasFDerivAt g (a • grad ε p x + b • grad ε q x) x :=
      (((radialPower_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have fderiv2_g : fderiv ℝ (fderiv ℝ g) = a • gradDer (E := E) ε p + b • gradDer ε q := by
    rw [fderiv_g]
    funext x
    have hh : HasFDerivAt ((fun y => a • grad ε p y) + fun y => b • grad ε q y)
        (a • gradDer ε p x + b • gradDer ε q x) x :=
      (((radialPower_grad_hasFDerivAt ε p he x).const_smul a).add
        ((radialPower_grad_hasFDerivAt ε q he x).const_smul b))
    exact hh.fderiv
  have goal (P : Prop)
      (aResult : (∀ x, ‖fderiv ℝ g x‖ ≤ ‖a‖*(|2*p| * ε^(p-1/2)) + ‖b‖*(|2*q| * ε^(q-1/2))) →
        (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
          ‖a‖*((|2*p|+|4*p*(p-1)|)*ε^(p-1)) + ‖b‖*((|2*q|+|4*q*(q-1)|)*ε^(q-1))) → P) : P := by
    apply aResult
    · rw [fderiv_g]
      intro x
      change ‖a • grad ε p x + b • grad ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_grad_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
    · rw [fderiv2_g]
      intro x
      change ‖a • gradDer ε p x + b • gradDer ε q x‖ ≤ _
      exact (ContinuousLinearMap.opNorm_add_le _ _).trans
        (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε p he (by linarith) x)
              (norm_nonneg a)))
          ((ContinuousLinearMap.opNorm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (radialPower_gradDer_uniform ε q he (by linarith) x)
              (norm_nonneg b))))
  constructor
  · exact goal _ (contDiff_two_kernelAverage μ g hg _ _ hgInt)
  · exact goal _ (laplacian_under_translate_integral μ g hg _ _ hgInt)

theorem bilaplacian_regularized_norm_average (ε : ℝ) (he : 0 < ε)
    (hm : Integrable (fun y : E => ‖y‖) μ) :
    Δ (Δ (kernelAverage μ (radialPower ε (1/2)))) =
      kernelAverage μ (Δ (Δ (radialPower (E := E) ε (1/2)))) := by
  rw [(laplacian_radialPower_average μ ε (1/2) he le_rfl (regularized_norm_translate_integrable μ ε he hm)).2]
  have h := (smul_pair_laplacian_average μ ε (-1/2) (-3/2)
    ((Module.finrank ℝ E : ℝ)-1) ε he (by norm_num) (by norm_num)).2
  rwa [←laplacian_regularized_norm ε he] at h

theorem bilaplacian_regularized_norm_average_negative (ε : ℝ) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (x : E) (S : ℝ) (hMass : 0 < μ (Metric.closedBall 0 S)) :
    (Δ (Δ (kernelAverage μ (radialPower ε (1/2))))) x < 0 := by
  rw [bilaplacian_regularized_norm_average μ ε he hm]
  exact integrated_regularized_bilaplacian_negative ε he he₁ hd x ‖x‖ S le_rfl hMass

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem positive_mass_closedBall [IsProbabilityMeasure μ] :
    ∃ S : ℝ, 0 < μ (Metric.closedBall (0:E) S) := by
  by_contra! h
  have hz (n : ℕ) : μ (Metric.closedBall (0:E) n) = 0 := nonpos_iff_eq_zero.mp (h n)
  have hAll : (⋃ n : ℕ, Metric.closedBall (0:E) n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n,hn⟩
  have hNull := measure_iUnion_null hz
  rw [hAll, measure_univ] at hNull
  exact one_ne_zero hNull

theorem strictConcaveOn_kernelAverage_norm_squared_radius [IsProbabilityMeasure μ]
    (hm : Integrable (fun y : E => ‖y‖) μ) (hd : 4 ≤ Module.finrank ℝ E)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ) (e : E) (he : ‖e‖ = 1) :
    StrictConcaveOn ℝ (Set.Ici 0)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)) := by
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨S,hS⟩ := positive_mass_closedBall (μ := μ)
  apply VarianceLocalConcavity.strictConcaveOn_of_quadratic_corrections P F
  · intro s _
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm (Real.sqrt s • e)).2
  · intro T hT
    let d : ℝ := Module.finrank ℝ E
    let K := μ.real (Metric.closedBall (0:E) S) *
      ((d-1)*(d-3)*((Real.sqrt T+S)^2+1)^(-3/2:ℝ))
    let c := K/(8*d*(d+2))
    have hd' : 4 ≤ d := by unfold d; exact_mod_cast hd
    have hK : 0 < K := by
      exact mul_pos (ENNReal.toReal_pos hS.ne' (measure_ne_top μ _))
        (mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _))
    have hc : 0 < c := div_pos hK (by positivity)
    refine ⟨c,hc,?_⟩
    intro n
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U := (laplacian_radialPower_average μ (ε n) (1/2)
      (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((d-1) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2)
        (hε n) le_rfl (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n)]
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) (d-1) (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (d-1)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := d) (by linarith) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      exact laplacian_radial_restriction U hU e he hUr r hr
    · intro r hr hrT
      rw [← laplacian_radial_restriction V hV e he hVr r hr]
      change (Δ (Δ U)) (r • e) ≤ _
      rw [bilaplacian_regularized_norm_average μ (ε n) (hε n) hm]
      have hBound : ‖r • e‖ ≤ Real.sqrt T := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      have hh := integrated_regularized_bilaplacian_uniform_bound (μ := μ)
        (ε n) (hε n) (hε₁ n) hd (r • e) (Real.sqrt T) S hBound
      change _ ≤ -8*d*(d+2)*(K/(8*d*(d+2)))
      have hcancel : -8*d*(d+2)*(K/(8*d*(d+2))) = -K := by
        field_simp
      rw [hcancel]
      change (∫ y, (Δ (Δ (radialPower (E := E) (ε n) (1/2)))) (r • e-y) ∂μ) ≤ -K
      refine hh.trans_eq ?_
      unfold K d
      ring


end VarianceRegularizedAverage
#print axioms VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius
#print axioms VarianceRegularizedAverage.bilaplacian_regularized_norm_average_negative
