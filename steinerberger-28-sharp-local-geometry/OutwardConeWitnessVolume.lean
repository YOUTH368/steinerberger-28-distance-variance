/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessMismatch
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual product Haar measure of the full mismatch, with explicit small-h
bound O(h^(1+m/2)), m being the transverse dimension. -/
theorem eventually_cone_mismatch_volume {c T:ℝ} (hc:0<c) (hc2:2<c^2)
    (hT:c+Real.sqrt (c^2-2)<T) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let K := calibratedConeWitness (E:=E) c h
    let μ := (volume : Measure ℝ).prod (volume : Measure E)
    μ.real ((K\ballSquared 1)∪(ballSquared 1\K)) ≤
      ((1+c*T+T^2)*T^(Module.finrank ℝ E)*
        (volume : Measure E).real (closedBall (0:E) 1))*
        h^((Module.finrank ℝ E:ℝ)/2+1) := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  filter_upwards [eventually_cone_mismatch_cylinder (E:=E) hc hc2 hT,hp] with h H hh
  dsimp only at H ⊢
  let K := calibratedConeWitness (E:=E) c h
  let μ := (volume : Measure ℝ).prod (volume : Measure E)
  let S := (K\ballSquared 1)∪(ballSquared 1\K)
  let I := Icc (1-h*(c*T+T^2)) (1+h)
  let D := closedBall (0:E) (Real.sqrt h*T)
  let m := Module.finrank ℝ E
  have hTp : 0<T := by linarith [Real.sqrt_nonneg (c^2-2)]
  have hr : 0<Real.sqrt h*T := by positivity
  have hfin : μ (I ×ˢ D)≠∞ := by
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  have hle : μ.real S≤μ.real (I ×ˢ D) :=
    ENNReal.toReal_mono hfin (measure_mono H)
  have hI : (volume : Measure ℝ).real I=h*(1+c*T+T^2) := by
    unfold I Measure.real
    have hn : 0≤1+h-(1-h*(c*T+T^2)) := by
      have hnon : 0≤h*(c*T+T^2) := by positivity
      linarith
    rw [Real.volume_Icc,ENNReal.toReal_ofReal hn]
    ring
  have hD : (volume : Measure E).real D=(Real.sqrt h*T)^m*
      (volume : Measure E).real (closedBall (0:E) 1) := Measure.addHaar_real_closedBall' volume 0 hr.le
  have hC : μ.real (I ×ˢ D)=(volume : Measure ℝ).real I*(volume : Measure E).real D := by
    unfold μ Measure.real
    rw [Measure.prod_prod,ENNReal.toReal_mul]
  change μ.real S≤_
  refine hle.trans_eq ?_
  rw [hC,hI,hD,mul_pow,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hh.le (1/2:ℝ) m]
  have hP : h^((m:ℝ)/2+1)=h^((1/2:ℝ)*(m:ℝ))*h := by
    rw [show (m:ℝ)/2+1=(1/2:ℝ)*(m:ℝ)+1 by ring,
      Real.rpow_add hh,Real.rpow_one]
  change _ = ((1+c*T+T^2)*T^m*(volume : Measure E).real (closedBall (0:E) 1))*h^((m:ℝ)/2+1)
  rw [hP]
  ring
end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_cone_mismatch_volume
