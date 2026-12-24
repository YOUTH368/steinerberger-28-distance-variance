/- SPDX-License-Identifier: MIT -/
import OutwardAngularCalibration
import OutwardRadialResidual
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual normalized top height at the square-root horizontal scale. -/
def normalizedTopHeight (K:Set (ℝ×E)) (h:ℝ) (x:E) : ℝ :=
  (top K (Real.sqrt h•x)-1)/h

/-- Calibrated affine-in-radius profile on the normalized horizontal disk. -/
def calibratedTopProfile (m:ℕ) (T:ℝ) (x:E) : ℝ :=
  1-(1+ConeCalibration.b (m:ℝ))*(‖x‖/T)

/-- Actual squared deviation from the calibrated cone top profile. -/
def normalizedTopResidual (K:Set (ℝ×E)) (h T:ℝ) (x:E) : ℝ :=
  (normalizedTopHeight K h x-calibratedTopProfile (Module.finrank ℝ E) T x)^2

omit [MeasurableSpace E] [BorelSpace E] in
theorem normalizedTopHeight_continuousOn
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hsafe:h*T^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) :
    ContinuousOn (normalizedTopHeight K h) (closedBall (0:E) T) := by
  let B := closedBall (0:E) T
  let A := closedBall (0:E) (1-h)
  have htop : ConcaveOn ℝ A (top K) :=
    top_concaveOn K hc hcv A (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have hmaps : MapsTo (fun x:E => Real.sqrt h • x) B (interior A) := by
    intro x hx
    apply ball_subset_interior_closedBall
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) (show 0≤1-h by linarith)).mp
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hh.le]
    have hx' : ‖x‖≤T := by simpa only [B,mem_closedBall,dist_zero_right] using hx
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hh.le).trans_lt hsafe
  have hcTop : ContinuousOn (fun x:E => top K (Real.sqrt h • x)) B :=
    htop.continuousOn_interior.comp (by fun_prop) hmaps
  unfold normalizedTopHeight
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem normalizedTopResidual_continuousOn
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hsafe:h*T^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) :
    ContinuousOn (normalizedTopResidual K h T) (closedBall (0:E) T) := by
  have hTop := normalizedTopHeight_continuousOn K hc hcv hh hh1 hsafe hinner
  unfold normalizedTopResidual calibratedTopProfile
  fun_prop

/-- Sharp actual angular energy estimate retaining the full squared
Haar L² residual from the optimal radial cone. -/
theorem actual_angular_top_energy_residual_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    (hm : 0<Module.finrank ℝ E)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0<T)
    (hsafe:h*T^2<(1-h)^2)
    (hcal:T^2/2=ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex:(1+h,(0:E))∈K) :
    (volume : Measure E).real (closedBall (0:E) 1) *
      (8*T^(Module.finrank ℝ E)/
        (((Module.finrank ℝ E:ℝ)+1)^2*((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4))) +
    (∫ x:E in closedBall 0 T,normalizedTopResidual K h T x) ≤
      ∫ x:E in closedBall 0 T,normalizedTopEnergy K h x := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  let m := Module.finrank ℝ E
  let k := m-1
  let A : ℝ := (8/(((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)))*T^(k+1)
  let f := normalizedTopEnergy K h
  let R := normalizedTopResidual K h T
  let σ := (volume : Measure E).toSphere
  have hkm : k+1=m := Nat.sub_add_cancel hm
  have hkm' : (k:ℝ)+1=(m:ℝ) := by exact_mod_cast hkm
  have hc' := normalizedTopEnergy_continuousOn K hc hcv hh hh1 hsafe hinner
  have hR' := normalizedTopResidual_continuousOn K hc hcv hh hh1 hsafe hinner
  have hf : IntegrableOn f (closedBall (0:E) T) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc'
  have hRi : IntegrableOn R (closedBall (0:E) T) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hR'
  obtain ⟨hInt,hEq⟩ := setIntegral_closedBall_polar_data volume f hT.le hf
  obtain ⟨hRInt,hREq⟩ := setIntegral_closedBall_polar_data volume R hT.le hRi
  change (∫ x:E in closedBall 0 T,f x)=
    ∫ θ:sphere (0:E) 1,(∫ t:ℝ in (0:ℝ)..T,t^k*f (t•(θ:E))) ∂σ at hEq
  change (∫ x:E in closedBall 0 T,R x)=
    ∫ θ:sphere (0:E) 1,(∫ t:ℝ in (0:ℝ)..T,t^k*R (t•(θ:E))) ∂σ at hREq
  have hRay (θ:sphere (0:E) 1) :
      A+(∫ t:ℝ in (0:ℝ)..T,t^k*R (t•(θ:E))) ≤
        ∫ t:ℝ in (0:ℝ)..T,t^k*f (t•(θ:E)) := by
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    let Z := radialProfile K h (θ:E)
    obtain ⟨hZ,cZ,hZ0,_⟩ := radial_profile_data K hc hcv hh hh1 hsafe hinner houter hapex (θ:E) hθ
    have hcal' : T^2/2=ConeCalibration.b ((k:ℝ)+1) := by rw [hkm']; exact hcal
    have hR := radial_calibration_residual_bound k Z hT hcal' hZ cZ hZ0
    have hPoint (t:ℝ) : t^k*f (t•(θ:E))=(Z t+t^2/2)^2*t^k := by
      unfold f normalizedTopEnergy Z radialProfile
      rw [smul_smul,norm_smul,Real.norm_eq_abs,hθ,mul_one,sq_abs]
      ring
    have hRPoint :
        (∫ t:ℝ in (0:ℝ)..T, t^k*R (t•(θ:E))) =
        ∫ t:ℝ in (0:ℝ)..T,(Z t-(1-(1+ConeCalibration.b ((k:ℝ)+1))*(t/T)))^2*t^k := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0≤t := by rw [uIcc_of_le hT.le] at ht; exact ht.1
      change t^k*R (t•(θ:E))=_
      unfold R normalizedTopResidual normalizedTopHeight calibratedTopProfile Z radialProfile
      rw [smul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,hθ,mul_one,hkm']
      ring
    rw [hRPoint]
    simp_rw [hPoint]
    exact hR
  have hI := integral_mono ((integrable_const A).add hRInt) hInt hRay
  change (∫ θ:sphere (0:E) 1,A+(∫ t:ℝ in (0:ℝ)..T,t^k*R (t•(θ:E))) ∂σ) ≤
    ∫ θ:sphere (0:E) 1,(∫ t:ℝ in (0:ℝ)..T,t^k*f (t•(θ:E))) ∂σ at hI
  have hRI : Integrable (fun θ:sphere (0:E) 1=>∫ t:ℝ in (0:ℝ)..T,t^k*R (t•(θ:E))) σ := hRInt
  rw [integral_add (integrable_const A) hRI,integral_const,smul_eq_mul] at hI
  rw [←hEq,←hREq] at hI
  have hσ : σ.real univ=(m:ℝ)*(volume : Measure E).real (closedBall (0:E) 1) := by
    unfold σ m
    rw [Measure.toSphere_real_apply_univ,
      Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0:E) 1]
  rw [hσ] at hI
  have hA : (m:ℝ)*(volume : Measure E).real (closedBall (0:E) 1)*A =
      (volume : Measure E).real (closedBall (0:E) 1) *
        (8*T^m/(((m:ℝ)+1)^2*((m:ℝ)+2)*((m:ℝ)+4))) := by
    unfold A
    rw [hkm]
    have hk2 : (k:ℝ)+2=(m:ℝ)+1 := by linarith
    have hk3 : (k:ℝ)+3=(m:ℝ)+2 := by linarith
    have hk5 : (k:ℝ)+5=(m:ℝ)+4 := by linarith
    rw [hkm',hk2,hk3,hk5]
    have hmpos : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
    field_simp
  rw [hA] at hI
  exact hI

end OutwardTopGraph
#print axioms OutwardTopGraph.normalizedTopHeight_continuousOn
#print axioms OutwardTopGraph.normalizedTopResidual_continuousOn
#print axioms OutwardTopGraph.actual_angular_top_energy_residual_lower
