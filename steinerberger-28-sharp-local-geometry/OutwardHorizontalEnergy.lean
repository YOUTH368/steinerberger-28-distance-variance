/- SPDX-License-Identifier: MIT -/
import OutwardAngularCalibration
import OutwardHorizontalDilation
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact horizontal dilation of the physical profile lower-bound integral.
The geometric factor is h^((m+4)/2), with m the transverse dimension. -/
theorem horizontal_energy_dilation
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0≤T)
    (hsafe:h*T^2<(1-h)^2)
    (hinner : ballSquared (1-h)⊆K) :
    h^2*(∫ y : E in closedBall 0 (Real.sqrt h*T),
      (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3) =
    h^(((Module.finrank ℝ E:ℝ)+4)/2) *
      ((∫ x : E in closedBall 0 T, normalizedTopEnergy K h x) -
        (6*h*(1+2*T^2)^3) * T^(Module.finrank ℝ E) *
          (volume : Measure E).real (closedBall (0:E) 1)) := by
  let m := Module.finrank ℝ E
  let D := closedBall (0:E) (Real.sqrt h*T)
  let B := closedBall (0:E) T
  let A := closedBall (0:E) (1-h)
  let err := 6*h*(1+2*T^2)^3
  let Q : E→ℝ := fun y => (((top K y-1)/h)+‖y‖^2/(2*h))^2-err
  have hr : 0<1-h := by linarith
  have hDin : D⊆ball (0:E) (1-h) := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    have hy' : ‖y‖≤Real.sqrt h*T := by simpa only [D,mem_closedBall,dist_zero_right] using hy
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hy' 2
    rw [mul_pow,Real.sq_sqrt hh.le] at hsq
    exact hsq.trans_lt hsafe
  have htop : ConcaveOn ℝ A (top K) :=
    top_concaveOn K hc hcv A (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have ctop : ContinuousOn (top K) D :=
    htop.continuousOn_interior.mono (hDin.trans ball_subset_interior_closedBall)
  have cQ : ContinuousOn Q D := by unfold Q; fun_prop
  have hQI : IntegrableOn Q D volume := ContinuousOn.integrableOn_compact
    (isCompact_closedBall _ _) cQ
  have hEnergy := normalizedTopEnergy_continuousOn K hc hcv hh hh1 hsafe hinner
  have hEI : IntegrableOn (normalizedTopEnergy K h) B volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hEnergy
  have hscale := setIntegral_closedBall_dilation (volume : Measure E) Q (Real.sqrt_pos.mpr hh) hQI
  have hEq (x:E) : Q (Real.sqrt h • x)=normalizedTopEnergy K h x-err := by
    unfold Q normalizedTopEnergy
    have hn : ‖Real.sqrt h • x‖^2/(2*h)=‖x‖^2/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
      field_simp
    rw [hn]
  simp_rw [hEq] at hscale
  have hconst : (∫ _ : E in B, err) =
      err*T^m*(volume : Measure E).real (closedBall (0:E) 1) := by
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
    change (volume : Measure E).real B*err=_
    rw [Measure.addHaar_real_closedBall' volume (0:E) hT]
    ring
  rw [integral_sub hEI (integrableOn_const measure_closedBall_lt_top.ne),hconst] at hscale
  change h^2*(∫ y in D, Q y)=h^(((m:ℝ)+4)/2) *
    ((∫ x in B, normalizedTopEnergy K h x)-err*T^m*(volume : Measure E).real (closedBall (0:E) 1))
  rw [hscale,←mul_assoc]
  have hpow : h^2*(Real.sqrt h)^m = h^(((m:ℝ)+4)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (h^(1/2:ℝ)) m,←Real.rpow_mul hh.le]
    rw [←Real.rpow_natCast h 2,←Real.rpow_add hh]
    congr 1
    ring
  rw [hpow]

/-- Fully integrated horizontal lower bound using the exact calibrated
outward top-energy coefficient, with explicit O(h) error. -/
theorem horizontal_calibrated_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    (hm : 0<Module.finrank ℝ E)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0<T)
    (hsafe:h*T^2<(1-h)^2)
    (hcal : T^2/2 = ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner : ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) :
    h^(((Module.finrank ℝ E:ℝ)+4)/2) *
      ((volume : Measure E).real (closedBall (0:E) 1) *
        (8*T^(Module.finrank ℝ E)/
          (((Module.finrank ℝ E:ℝ)+1)^2*((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4))) -
        (6*h*(1+2*T^2)^3) * T^(Module.finrank ℝ E) *
          (volume : Measure E).real (closedBall (0:E) 1)) ≤
    h^2*(∫ y : E in closedBall 0 (Real.sqrt h*T),
      (((top K y-1)/h)+‖y‖^2/(2*h))^2-6*h*(1+2*T^2)^3) := by
  rw [horizontal_energy_dilation K hc hcv hh hh1 hT.le hsafe hinner]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (actual_angular_top_energy_lower K hc hcv hm hh hh1 hT hsafe hcal hinner houter hapex) _)
    (Real.rpow_nonneg hh.le _)

end OutwardTopGraph
#print axioms OutwardTopGraph.horizontal_energy_dilation
#print axioms OutwardTopGraph.horizontal_calibrated_lower
