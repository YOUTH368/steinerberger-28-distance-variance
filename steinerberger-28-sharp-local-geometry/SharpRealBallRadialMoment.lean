/- SPDX-License-Identifier: MIT -/
import SharpBoundaryMeanRadial
set_option warningAsError true
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal RealInnerProductSpace
namespace SharpVarianceLocal

/-- Classical exact radial Haar density integral for a positive real power. -/
theorem polar_radial_real_power_integral (n : ℕ) {q : ℝ} (hq : 0<q) :
    (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^q else 0 ∂Measure.volumeIoiPow n) =
      1/((n:ℝ)+q+1) := by
  let f : ℝ→ℝ := (Iic (1:ℝ)).indicator (fun x => x^((n:ℝ)+q))
  have hh :
      (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^q else 0 ∂Measure.volumeIoiPow n)
        = ∫ x in Ioi (0:ℝ), f x := by
    rw [Measure.volumeIoiPow]
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const _).real_toNNReal)]
    rw [←integral_subtype_comap measurableSet_Ioi f]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg x.2.le _)]
    change (x:ℝ)^n*(if (x:ℝ)≤1 then (x:ℝ)^q else 0)=f x
    by_cases hx : (x:ℝ)≤1
    · simp only [f,if_pos hx,indicator_of_mem (show (x:ℝ)∈Iic (1:ℝ) from hx)]
      rw [Real.rpow_add x.2,Real.rpow_natCast]
    · simp [f,hx]
  rw [hh]
  unfold f
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    integral_rpow (Or.inl (by linarith [show 0≤(n:ℝ) by positivity] : -1<(n:ℝ)+q))]
  rw [Real.one_rpow,Real.zero_rpow (by positivity : (n:ℝ)+q+1≠0),sub_zero]

#print axioms polar_radial_real_power_integral
end SharpVarianceLocal

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual radial moment of the uniform unit ball for every positive real
power q. This is the classical value d/(d+q) for the genuine Haar law. -/
theorem actual_unitBall_radial_real_power_moment (hd : 0<Module.finrank ℝ E)
    {q : ℝ} (hq : 0<q) :
    let d : ℝ := Module.finrank ℝ E
    (∫ x : E, ‖x‖^q ∂(unitBallProb : Measure E)) = d/(d+q) := by
  dsimp only
  let μ := (volume : Measure E)
  let D := Module.finrank ℝ E
  let d : ℝ := D
  let B := closedBall (0:E) 1
  let V := μ.real B
  let F := B.indicator (fun x : E=>‖x‖^q)
  let σ := μ.toSphere
  let ν := Measure.volumeIoiPow (D-1)
  have hd' : 0<D := hd
  have hdR : 0<d := by
    change 0<(D:ℝ); exact_mod_cast hd'
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne' measure_closedBall_lt_top.ne
  have hPoint (z : sphere (0:E) 1 × Ioi (0:ℝ)) :
      F ((z.2:ℝ) • (z.1:E)) = if (z.2:ℝ)≤1 then (z.2:ℝ)^q else 0 := by
    have hu : ‖(z.1:E)‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp z.1.property
    have hr : 0<(z.2:ℝ) := z.2.property
    have hnorm : ‖(z.2:ℝ) • (z.1:E)‖=(z.2:ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
    have hmem : (z.2:ℝ) • (z.1:E)∈B ↔ (z.2:ℝ)≤1 := by
      change dist ((z.2:ℝ) • (z.1:E)) 0≤1 ↔ _
      rw [dist_zero_right,hnorm]
    by_cases h : (z.2:ℝ)≤1
    · rw [show F ((z.2:ℝ) • (z.1:E))=‖(z.2:ℝ) • (z.1:E)‖^q from indicator_of_mem (hmem.mpr h) _,
        hnorm,if_pos h]
    · rw [show F ((z.2:ℝ) • (z.1:E))=0 from indicator_of_notMem (mt hmem.mp h) _,if_neg h]
  have hPol := haar_integral_polar_full hd F
  change (∫ x,F x ∂μ) = ∫ z,F ((z.2:ℝ) • (z.1:E)) ∂σ.prod ν at hPol
  simp_rw [hPoint] at hPol
  let p := fun r : Ioi (0:ℝ) => if (r:ℝ)≤1 then (r:ℝ)^q else 0
  change (∫ x,F x ∂μ) = ∫ z : sphere (0:E) 1 × Ioi (0:ℝ),p z.2 ∂σ.prod ν at hPol
  rw [integral_fun_snd p] at hPol
  have hVeq : V=μ.real (ball (0:E) 1) := by
    unfold V B
    rw [Measure.addHaar_real_closedBall μ (0:E) (by norm_num : (0:ℝ)≤1)]
    simp
  have hσ : σ.real univ=d*V := by
    unfold σ
    rw [Measure.toSphere_real_apply_univ,hVeq]
  rw [hσ,smul_eq_mul] at hPol
  have hI := SharpVarianceLocal.polar_radial_real_power_integral (D-1) hq
  change (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^q else 0 ∂ν) = _ at hI
  have heq : ((D-1:ℕ):ℝ)+q+1=d+q := by
    rw [Nat.cast_sub (show 1≤D by omega),Nat.cast_one]
    change (D:ℝ)-1+q+1=(D:ℝ)+q
    ring
  rw [hI,heq] at hPol
  change (∫ x,F x ∂μ) = d*V*(1/(d+q)) at hPol
  change (∫ x : E, ‖x‖^q ∂normalizedVolume B) = d/(d+q)
  rw [integral_normalizedVolume_real,←integral_indicator hB]
  change V⁻¹*(∫ x,F x ∂μ) = _
  rw [hPol]
  field_simp

#print axioms actual_unitBall_radial_real_power_moment
end ConvexDistancePolar
