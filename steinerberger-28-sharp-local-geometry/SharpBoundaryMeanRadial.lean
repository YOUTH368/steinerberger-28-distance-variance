/- SPDX-License-Identifier: MIT -/
import SharpBoundaryDerivativeValue
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual centered-unit-ball radius power moment via the Haar polar density. -/
theorem actual_unitBall_radial_power_moment (hd : 0<Module.finrank ℝ E) (k : ℕ) :
    let d : ℝ := Module.finrank ℝ E
    (∫ x : E, ‖x‖^k ∂(unitBallProb : Measure E)) = d/(d+k) := by
  dsimp only
  let μ := (volume : Measure E)
  let D := Module.finrank ℝ E
  let d : ℝ := D
  let B := closedBall (0:E) 1
  let V := μ.real B
  let F := B.indicator (fun x : E=>‖x‖^k)
  let σ := μ.toSphere
  let ν := Measure.volumeIoiPow (D-1)
  have hd' : 0<D := hd
  have hdR : 0<d := by
    change 0<(D:ℝ); exact_mod_cast hd'
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne' measure_closedBall_lt_top.ne
  have hPoint (z : sphere (0:E) 1 × Ioi (0:ℝ)) :
      F ((z.2:ℝ) • (z.1:E)) = if (z.2:ℝ)≤1 then (z.2:ℝ)^k else 0 := by
    have hu : ‖(z.1:E)‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp z.1.property
    have hr : 0<(z.2:ℝ) := z.2.property
    have hnorm : ‖(z.2:ℝ) • (z.1:E)‖=(z.2:ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
    have hmem : (z.2:ℝ) • (z.1:E)∈B ↔ (z.2:ℝ)≤1 := by
      change dist ((z.2:ℝ) • (z.1:E)) 0≤1 ↔ _
      rw [dist_zero_right,hnorm]
    by_cases h : (z.2:ℝ)≤1
    · rw [show F ((z.2:ℝ) • (z.1:E))=‖(z.2:ℝ) • (z.1:E)‖^k from indicator_of_mem (hmem.mpr h) _,
        hnorm,if_pos h]
    · rw [show F ((z.2:ℝ) • (z.1:E))=0 from indicator_of_notMem (mt hmem.mp h) _,if_neg h]
  have hPol := haar_integral_polar_full hd F
  change (∫ x,F x ∂μ) = ∫ z,F ((z.2:ℝ) • (z.1:E)) ∂σ.prod ν at hPol
  simp_rw [hPoint] at hPol
  let q := fun r : Ioi (0:ℝ) => if (r:ℝ)≤1 then (r:ℝ)^k else 0
  change (∫ x,F x ∂μ) = ∫ z : sphere (0:E) 1 × Ioi (0:ℝ),q z.2 ∂σ.prod ν at hPol
  rw [integral_fun_snd q] at hPol
  have hVeq : V=μ.real (ball (0:E) 1) := by
    unfold V B
    rw [Measure.addHaar_real_closedBall μ (0:E) (by norm_num : (0:ℝ)≤1)]
    simp
  have hσ : σ.real univ=d*V := by
    unfold σ
    rw [Measure.toSphere_real_apply_univ,hVeq]
  rw [hσ,smul_eq_mul] at hPol
  have hI := SharpVarianceLocal.polar_radial_power_integral (D-1) k 1
  change (∫ r : Ioi (0:ℝ), if (r:ℝ)≤1 then (r:ℝ)^k else 0 ∂ν) = _ at hI
  rw [hI, max_eq_right (by norm_num : (0:ℝ)≤1),one_pow,
    show D-1+k+1=D+k by omega,Nat.cast_add] at hPol
  change (∫ x,F x ∂μ) = d*V*(1/(d+k)) at hPol
  change (∫ x : E, ‖x‖^k ∂normalizedVolume B) = d/(d+k)
  rw [integral_normalizedVolume_real, ← integral_indicator hB]
  change V⁻¹*(∫ x,F x ∂μ) = _
  rw [hPol]
  field_simp

/-- The inner integral over the subordinate-radius ball is exactly the
radius^(d+1)-scaled boundary potential. -/
theorem actual_subordinate_radius_potential (hd : 0<Module.finrank ℝ E)
    (e : E) (he : ‖e‖=1) (x : E) (hx : x∈closedBall (0:E) 1) :
    (∫ y : E in closedBall (0:E) ‖x‖, ‖x-y‖ ∂(unitBallProb : Measure E)) =
      ‖x‖^(Module.finrank ℝ E+1)*VarianceCut.distancePotential (unitBallProb : Measure E) e := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let μ := (volume : Measure E)
  let β := (unitBallProb : Measure E)
  let B := closedBall (0:E) 1
  let V := μ.real B
  let r := ‖x‖
  let C := closedBall (0:E) r
  let P := VarianceCut.distancePotential β
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hC : MeasurableSet C := isClosed_closedBall.measurableSet
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne' measure_closedBall_lt_top.ne
  have hr₀ : 0≤r := norm_nonneg _
  have hr₁ : r≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hx
  have hsub : C⊆B := closedBall_subset_closedBall hr₁
  have hrestrict : β.restrict C=(μ B)⁻¹ • μ.restrict C := by
    change (((μ B)⁻¹ • μ.restrict B).restrict C) = _
    rw [Measure.restrict_smul, Measure.restrict_restrict hC,inter_eq_left.mpr hsub]
  change (∫ y : E in C, ‖x-y‖ ∂β) = r^(Module.finrank ℝ E+1)*P e
  rw [hrestrict,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change V⁻¹*(∫ y : E in C, ‖x-y‖ ∂μ) = _
  by_cases hr : r=0
  · have hCeq : C={0} := by unfold C;rw [hr,closedBall_zero]
    rw [hCeq,hr,zero_pow (by omega : Module.finrank ℝ E+1≠0),zero_mul]
    rw [Measure.restrict_singleton,measure_singleton,zero_smul,integral_zero_measure,mul_zero]
  · have hrp : 0<r := lt_of_le_of_ne hr₀ (by intro h;exact hr h.symm)
    let u := r⁻¹ • x
    have hu : ‖u‖=1 := by
      unfold u
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr₀)]
      change r⁻¹*r=1
      exact inv_mul_cancel₀ hr
    have hru : r • u=x := by
      unfold u
      rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    have hpre := affinity_preimage_closedBall (0:E) r 1 hrp
    rw [mul_one] at hpre
    have hMap := normalizedVolume_map_affinity C hC 0 r hrp
    change (normalizedVolume ((fun z : E => 0+r • z) ⁻¹' C)).map (fun z : E => 0+r • z) =
      normalizedVolume C at hMap
    rw [hpre] at hMap
    change β.map (fun z : E => 0+r • z)=normalizedVolume C at hMap
    have hPu : P u=P e :=
      VarianceCut.potential_eq_of_norm_eq β (fun L=>unitBallProb_map_isometry L) (hu.trans he.symm)
    have hExp : (∫ y : E, ‖x-y‖ ∂normalizedVolume C)=r*P e := by
      rw [←hMap,integral_map (by fun_prop) (by fun_prop)]
      calc
        _ = ∫ y : E, r*‖u-y‖ ∂β := by
          apply integral_congr_ae
          exact Eventually.of_forall fun y => by
            change ‖x-(0+r • y)‖=r*‖u-y‖
            rw [zero_add,←hru,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hrp]
        _ = _ := by
          rw [integral_const_mul]
          change r*P u=r*P e
          rw [hPu]
    have hVolC : 0<μ.real C := ENNReal.toReal_pos (measure_closedBall_pos μ 0 hrp).ne'
      measure_closedBall_lt_top.ne
    have hRaw := integral_normalizedVolume_real C (fun y => ‖x-y‖)
    change _ = (μ.real C)⁻¹*(∫ y : E in C,‖x-y‖ ∂μ) at hRaw
    rw [hExp] at hRaw
    have hRaw' : (∫ y : E in C,‖x-y‖ ∂μ)=μ.real C*(r*P e) := by
      apply (mul_left_cancel₀ (inv_ne_zero hVolC.ne'))
      rw [←hRaw,←mul_assoc,inv_mul_cancel₀ hVolC.ne',one_mul]
    have hMass : μ.real C = r^(Module.finrank ℝ E)*V :=
      Measure.addHaar_real_closedBall' μ 0 hr₀
    rw [hRaw',hMass,pow_succ]
    field_simp

#print axioms actual_unitBall_radial_power_moment
#print axioms actual_subordinate_radius_potential
end ConvexDistancePolar
