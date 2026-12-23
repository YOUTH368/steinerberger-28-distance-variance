/- SPDX-License-Identifier: MIT -/
import UnitBallCapMassUpper
import SymmetricCapRescale
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolarSharp
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Upper cap-shaving rate in integer-power form, no dimension-specific
volume constant or explicit sphere area is required. -/
theorem symmetric_cap_mass_sq_upper (e : E) (he : ‖e‖=1)
    (hd : 0<Module.finrank ℝ E) (h : ℝ) (hh : 0<h) (hh1 : h≤1) :
    let B := closedBall (0:E) 1
    let ε := (volume : Measure E).real (B\capTruncation e h)/(volume : Measure E).real B
    ε^2 ≤ 4*8^(Module.finrank ℝ E-1)*h^(Module.finrank ℝ E+1) := by
  dsimp only
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let ε := μ.real (B\capTruncation e h)/μ.real B
  let T₁ := B∩{x : E | 1-h<⟪e,x⟫_ℝ}
  let T₂ := B∩{x : E | 1-h<⟪-e,x⟫_ℝ}
  let r := Real.sqrt (2*h)
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hBpos : 0<μ.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos μ (0:E) zero_lt_one).ne' hBfin
  have hT1 : MeasurableSet T₁ := isClosed_closedBall.measurableSet.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hT2 : MeasurableSet T₂ := isClosed_closedBall.measurableSet.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hTf : μ (T₁∪T₂)≠∞ := measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) hBfin
  have hsub : B\capTruncation e h⊆T₁∪T₂ := by
    intro x hx
    have hcap : 1-h < |⟪e,x⟫_ℝ| := by
      by_contra! hn
      exact hx.2 ⟨hx.1,hn⟩
    rcases le_or_gt 0 ⟪e,x⟫_ℝ with hp|hp
    · rw [abs_of_nonneg hp] at hcap
      exact Or.inl ⟨hx.1,hcap⟩
    · rw [abs_of_neg hp] at hcap
      exact Or.inr ⟨hx.1,by change 1-h < ⟪-e,x⟫_ℝ; rw [inner_neg_left]; exact hcap⟩
  have hcomp := measureReal_mono (μ:=μ) hsub hTf
  have hu := measureReal_union_le (μ:=μ) T₁ T₂
  have hsum : ε≤μ.real T₁/μ.real B+μ.real T₂/μ.real B := by
    unfold ε; rw [←add_div]
    exact div_le_div_of_nonneg_right (hcomp.trans hu) hBpos.le
  have h₁ := unit_ball_single_cap_mass_upper e he h hh hh1
  have h₂ := unit_ball_single_cap_mass_upper (-e) (by simpa using he) h hh hh1
  change μ.real T₁/μ.real B≤h*(2*r)^(Module.finrank ℝ E-1) at h₁
  change μ.real T₂/μ.real B≤h*(2*r)^(Module.finrank ℝ E-1) at h₂
  have hε : ε≤2*h*(2*r)^(Module.finrank ℝ E-1) := by nlinarith only [hsum,h₁,h₂]
  have hε0 : 0≤ε := div_nonneg measureReal_nonneg measureReal_nonneg
  have hs := pow_le_pow_left₀ hε0 hε 2
  change ε^2≤_
  refine hs.trans_eq ?_
  let n := Module.finrank ℝ E-1
  change (2*h*(2*r)^n)^2=4*8^n*h^(Module.finrank ℝ E+1)
  have hpow : ((2*r)^n)^2=((2*r)^2)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n]
  have hr2 : (2*r)^2=8*h := by rw [mul_pow,show r^2=2*h from Real.sq_sqrt (by positivity : 0≤2*h)]; ring
  rw [mul_pow,hpow,hr2,mul_pow,show Module.finrank ℝ E+1=2+n by unfold n; omega,pow_add]
  ring

/-- A conservative explicit small parameter range ensures cap deficit≤h/4. -/
theorem symmetric_cap_mass_small (e : E) (he : ‖e‖=1)
    (hd : 2≤Module.finrank ℝ E) (h : ℝ) (hh : 0<h)
    (hhSmall : h≤1/(64*8^(Module.finrank ℝ E-1))) :
    (volume : Measure E).real (closedBall (0:E) 1\capTruncation e h)/
      (volume : Measure E).real (closedBall (0:E) 1)≤h/4 := by
  let n := Module.finrank ℝ E-1
  let ε := (volume : Measure E).real (closedBall (0:E) 1\capTruncation e h)/
      (volume : Measure E).real (closedBall (0:E) 1)
  have hn : 1≤n := by unfold n; omega
  have hA : 1≤(8:ℝ)^n := one_le_pow₀ (by norm_num)
  have hAp : 0<(8:ℝ)^n := by positivity
  have hs : h*(64*8^n)≤1 := (le_div_iff₀ (by positivity : 0<64*(8:ℝ)^n)).mp hhSmall
  have hh1 : h≤1:= by nlinarith only [hs,mul_le_mul_of_nonneg_left hA (show 0≤64*h by positivity)]
  have hp := symmetric_cap_mass_sq_upper e he (by omega) h hh hh1
  change ε^2≤4*8^n*h^(Module.finrank ℝ E+1) at hp
  have hpow : h^n≤h := by
    simpa only [pow_one] using pow_le_pow_of_le_one hh.le hh1 hn
  have hc : 4*(8:ℝ)^n*h≤1/16 := by nlinarith only [hs]
  have hc' := mul_le_mul_of_nonneg_left hpow (show 0≤4*(8:ℝ)^n by positivity)
  have hbound : ε^2≤(h/4)^2 := by
    rw [show Module.finrank ℝ E+1=2+n by unfold n; omega,pow_add] at hp
    have hmul := mul_le_mul_of_nonneg_right (hc'.trans hc) (sq_nonneg h)
    nlinarith only [hp,hmul]
  exact (sq_le_sq₀ (div_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)).mp hbound

#print axioms symmetric_cap_mass_sq_upper
#print axioms symmetric_cap_mass_small
end ConvexDistancePolarSharp
