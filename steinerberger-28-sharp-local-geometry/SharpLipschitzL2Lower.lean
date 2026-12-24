/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A large pointwise deviation of a Lipschitz function on a closed ball
forces positive Haar L² mass, uniformly even if the point is on the
boundary. The proof uses an inset ball of radius ρ. -/
theorem lipschitz_ball_L2_lower_of_large
    (f:E→ℝ) {T A ρ ε:ℝ} (hT:0<T) (hA:0≤A) (hρ:0<ρ) (hρT:ρ≤T)
    (hε:0<ε) (hsmall:2*ρ*A≤ε/2)
    (hLip:LipschitzOnWith (Real.toNNReal A) f (closedBall (0:E) T))
    (hInt:IntegrableOn (fun x:E=>f x^2) (closedBall (0:E) T) volume)
    (x:E) (hx:x∈closedBall (0:E) T) (hxlarge:ε≤|f x|) :
    (ε/2)^2*ρ^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1) ≤
      ∫ y:E in closedBall (0:E) T,f y^2 := by
  let α := 1-ρ/T
  let p := α•x
  let D := closedBall p ρ
  let B := closedBall (0:E) T
  have hxN : ‖x‖≤T := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hα : 0≤α := sub_nonneg.mpr ((div_le_one hT).2 hρT)
  have hα1 : α≤1 := by unfold α; linarith [div_nonneg hρ.le hT.le]
  have hαT : α*T=T-ρ := by unfold α; field_simp
  have hpN : ‖p‖≤T-ρ := by
    unfold p
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα,←hαT]
    exact mul_le_mul_of_nonneg_left hxN hα
  have hxp : dist x p≤ρ := by
    rw [dist_eq_norm]
    have heq : x-p=(ρ/T)•x := by
      unfold p α
      rw [sub_smul,one_smul]
      simp
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hρ.le hT.le)]
    have hh := mul_le_mul_of_nonneg_left hxN (div_nonneg hρ.le hT.le)
    rwa [div_mul_cancel₀ _ hT.ne'] at hh
  have hsub : D⊆B := by
    intro y hy
    have hyp : dist y p≤ρ := mem_closedBall.mp hy
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖y‖ = ‖(y-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖y-p‖+‖p‖ := norm_add_le _ _
      _ ≤ T := by rw [dist_eq_norm] at hyp; linarith
  have hlarge (y:E) (hy:y∈D) : (ε/2)^2≤f y^2 := by
    have hd : dist x y≤2*ρ := by
      have hy' := mem_closedBall.mp hy
      have hh := dist_triangle x p y
      rw [dist_comm p y] at hh
      linarith
    have hLip' := hLip.dist_le_mul x hx y (hsub hy)
    rw [Real.coe_toNNReal _ hA,Real.dist_eq] at hLip'
    have hdiff : |f x-f y|≤ε/2 := hLip'.trans
      ((mul_le_mul_of_nonneg_left hd hA).trans (by linarith only [hsmall]))
    have htri : |f x|≤|f x-f y|+|f y| := by
      have h := abs_add_le (f x-f y) (f y)
      rw [sub_add_cancel] at h
      exact h
    have hFy : ε/2≤|f y| := by linarith
    have hsq := pow_le_pow_left₀ (show 0≤ε/2 by positivity) hFy 2
    rwa [sq_abs] at hsq
  have hDMeas : MeasurableSet D := isClosed_closedBall.measurableSet
  have hDInt : IntegrableOn (fun y:E=>f y^2) D volume := hInt.mono_set hsub
  have hcInt : IntegrableOn (fun _:E=>(ε/2)^2) D volume := integrableOn_const measure_closedBall_lt_top.ne
  have hcomp := setIntegral_mono_on hcInt hDInt hDMeas hlarge
  have hmono := setIntegral_mono_set hInt
    (ae_of_all _ (fun y:E=>sq_nonneg (f y)))
    (ae_of_all _ (fun y hy=>hsub hy))
  have hVol : (volume:Measure E).real D =
      ρ^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1) :=
    Measure.addHaar_real_closedBall' volume p hρ.le
  have hConst : (∫ y:E in D,(ε/2)^2)=(ε/2)^2*
      ρ^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1) := by
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
    change (volume:Measure E).real D*(ε/2)^2=_
    rw [hVol]
    ring
  rw [hConst] at hcomp
  exact hcomp.trans hmono

end SharpMomentGeometry
#print axioms SharpMomentGeometry.lipschitz_ball_L2_lower_of_large
