/- SPDX-License-Identifier: MIT -/
import OutwardCompactTopGraph
import OutwardPolarIntegralData
import OutwardRadialCalibration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Interval

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual energy of the normalized upper profile over the horizontal disk. -/
def normalizedTopEnergy (K : Set (ℝ × E)) (h:ℝ) (x:E) : ℝ :=
  (((top K (Real.sqrt h • x)-1)/h)+‖x‖^2/2)^2

omit [MeasurableSpace E] [BorelSpace E] in
/-- The normalized top energy is continuous and integrable on the horizontal
disk under the explicit inner ball projection condition. -/
theorem normalizedTopEnergy_continuousOn
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hsafe:h*T^2<(1-h)^2)
    (hinner : ballSquared (1-h)⊆K) :
    ContinuousOn (normalizedTopEnergy K h) (closedBall (0:E) T) := by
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
  unfold normalizedTopEnergy
  fun_prop

/-- Exact angular integration of the sharp scalar radial calibration for
actual compact convex product-body top graphs, with Haar volume and no
unproved profile hypothesis. -/
theorem actual_angular_top_energy_lower
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    (hm : 0<Module.finrank ℝ E)
    {h T:ℝ} (hh:0<h) (hh1:h≤1/2) (hT:0<T)
    (hsafe:h*T^2<(1-h)^2)
    (hcal : T^2/2 = ConeCalibration.b (Module.finrank ℝ E:ℝ))
    (hinner : ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) :
    (volume : Measure E).real (closedBall (0:E) 1) *
      (8*T^(Module.finrank ℝ E)/
        (((Module.finrank ℝ E:ℝ)+1)^2*((Module.finrank ℝ E:ℝ)+2)*((Module.finrank ℝ E:ℝ)+4))) ≤
      ∫ x : E in closedBall 0 T, normalizedTopEnergy K h x := by
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hm
  let m := Module.finrank ℝ E
  let k := m-1
  let A : ℝ := (8/(((k:ℝ)+1)*((k:ℝ)+2)^2*((k:ℝ)+3)*((k:ℝ)+5)))*T^(k+1)
  let f := normalizedTopEnergy K h
  let σ := (volume : Measure E).toSphere
  have hkm : k+1=m := Nat.sub_add_cancel hm
  have hkm' : (k:ℝ)+1=(m:ℝ) := by exact_mod_cast hkm
  have hc' := normalizedTopEnergy_continuousOn K hc hcv hh hh1 hsafe hinner
  have hf : IntegrableOn f (closedBall (0:E) T) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc'
  obtain ⟨hInt,hEq⟩ := setIntegral_closedBall_polar_data volume f hT.le hf
  change (∫ x : E in closedBall 0 T, f x) =
    ∫ θ:sphere (0:E) 1, (∫ t:ℝ in (0:ℝ)..T,t^k*f (t•(θ:E))) ∂σ at hEq
  have hRay (θ:sphere (0:E) 1) :
      A ≤ ∫ t : ℝ in (0:ℝ)..T, t^k*f (t•(θ:E)) := by
    have hθ : ‖(θ:E)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
    let Z := radialProfile K h (θ:E)
    obtain ⟨hZ,cZ,hZ0,_⟩ := radial_profile_data K hc hcv hh hh1 hsafe hinner houter hapex (θ:E) hθ
    have hcal' : T^2/2=ConeCalibration.b ((k:ℝ)+1) := by rw [hkm']; exact hcal
    have hR := radial_calibration_bound k Z hT hcal' hZ cZ hZ0
    have hPoint (t:ℝ) : t^k*f (t•(θ:E))=(Z t+t^2/2)^2*t^k := by
      unfold f normalizedTopEnergy Z radialProfile
      rw [smul_smul,norm_smul,Real.norm_eq_abs,hθ,mul_one,sq_abs]
      ring
    simp_rw [hPoint]
    exact hR
  have hI := integral_mono (integrable_const A) hInt hRay
  rw [integral_const,smul_eq_mul] at hI
  rw [←hEq] at hI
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
#print axioms OutwardTopGraph.normalizedTopEnergy_continuousOn
#print axioms OutwardTopGraph.actual_angular_top_energy_lower
