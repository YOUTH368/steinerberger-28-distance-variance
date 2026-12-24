/- SPDX-License-Identifier: MIT -/
import SharpLipschitzL2Lower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace SharpMomentGeometry
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A large deviation on the closed annulus T≤‖x‖≤R forces positive
Haar L² mass in the actual outer annulus T<‖y‖≤R+1. The shifted small ball
avoids both the inner excluded disk and the outer boundary. -/
theorem lipschitz_annulus_L2_lower_of_large
    (f:E→ℝ) {T R A ρ ε:ℝ} (hT:0<T) (hA:0≤A) (hρ:0<ρ) (hρ1:3*ρ≤1)
    (hε:0<ε) (hsmall:3*ρ*A≤ε/2)
    (hLip:LipschitzOnWith (Real.toNNReal A) f (closedBall (0:E) (R+1)))
    (hInt:IntegrableOn (fun x:E=>f x^2) (closedBall (0:E) (R+1)\closedBall 0 T) volume)
    (x:E) (hxT:T≤‖x‖) (hxR:‖x‖≤R) (hxlarge:ε≤|f x|) :
    (ε/2)^2*ρ^(Module.finrank ℝ E)*(volume:Measure E).real (closedBall (0:E) 1) ≤
      ∫ y:E in (closedBall 0 (R+1)\closedBall 0 T),f y^2 := by
  let α := 1+2*ρ/‖x‖
  let p := α•x
  let D := closedBall p ρ
  let B := closedBall (0:E) (R+1)
  let S := B\closedBall (0:E) T
  have hx0 : 0<‖x‖ := hT.trans_le hxT
  have hα : 0≤α := by unfold α; positivity
  have hpN : ‖p‖=‖x‖+2*ρ := by
    unfold p α
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    unfold α
    field_simp
  have hxp : dist x p=2*ρ := by
    rw [dist_eq_norm]
    have heq : x-p=-(2*ρ/‖x‖)•x := by
      unfold p α
      rw [add_smul,one_smul,sub_add_cancel_left,neg_smul]
    rw [heq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0≤2*ρ/‖x‖),div_mul_cancel₀ _ hx0.ne']
  have hsub : D⊆S := by
    intro y hy
    have hyp : dist y p≤ρ := mem_closedBall.mp hy
    have hnyp : ‖y-p‖≤ρ := by simpa only [dist_eq_norm] using hyp
    have hpy : ‖p-y‖≤ρ := by rwa [norm_sub_rev]
    have hup := norm_add_le (y-p) p
    have hlo := norm_add_le (p-y) y
    rw [sub_add_cancel] at hup hlo
    constructor
    · rw [mem_closedBall,dist_zero_right]
      linarith
    · rw [mem_closedBall,dist_zero_right]
      linarith
  have hxB : x∈B := by rw [mem_closedBall,dist_zero_right]; linarith
  have hlarge (y:E) (hy:y∈D) : (ε/2)^2≤f y^2 := by
    have hd : dist x y≤3*ρ := by
      have hy' := mem_closedBall.mp hy
      have hh := dist_triangle x p y
      rw [dist_comm p y] at hh
      linarith
    have hLip' := hLip.dist_le_mul x hxB y (hsub hy).1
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
    (ae_of_all _ (fun y:E=>sq_nonneg (f y))) (ae_of_all _ (fun y hy=>hsub hy))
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
#print axioms SharpMomentGeometry.lipschitz_annulus_L2_lower_of_large
