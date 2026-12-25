/- SPDX-License-Identifier: MIT -/
import RadialAnnulusHaarVolume
import OutwardConeWitnessPolynomial
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Interval InnerProductSpace
namespace OutwardTopGraph

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Exact actual Haar radial power moment in a closed ball, obtained
from genuine polar disintegration. The natural exponent can be arbitrary. -/
theorem closedBall_haar_radial_power_moment (hd:0<Module.finrank ℝ F)
    (k:ℕ) {r:ℝ} (hr:0≤r) :
    (∫ x:F in closedBall 0 r,‖x‖^k) =
      ((Module.finrank ℝ F:ℝ)*(volume:Measure F).real (closedBall (0:F) 1)) *
        (r^(Module.finrank ℝ F+k)/((Module.finrank ℝ F:ℝ)+k)) := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos hd
  let m := Module.finrank ℝ F
  let n := m-1
  let f : F→ℝ := fun y=>‖y‖^k
  have hf : IntegrableOn f (closedBall 0 r) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold f; fun_prop)
  obtain ⟨_,hEq⟩ := setIntegral_closedBall_polar_data volume f hr hf
  have hRay (θ:sphere (0:F) 1) :
      (∫ t:ℝ in (0:ℝ)..r,t^n*f (t•(θ:F))) =
        r^(m+k)/((m:ℝ)+k) := by
    have hChange : (∫ t:ℝ in (0:ℝ)..r,t^n*f (t•(θ:F))) =
        ∫ t:ℝ in (0:ℝ)..r,t^(n+k) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0≤t := by rw [uIcc_of_le hr] at ht; exact ht.1
      have hθ : ‖(θ:F)‖=1 := mem_sphere_zero_iff_norm.mp θ.property
      change t^n * ‖t • (θ:F)‖^k = t^(n+k)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,hθ,mul_one,←pow_add]
    rw [hChange,integral_pow]
    have hN : n+k+1=m+k := by unfold n m; omega
    rw [hN,Nat.cast_add,zero_pow (by omega : m+k≠0),sub_zero]
    have hCast : (n:ℝ)+1=m := by exact_mod_cast (show n+1=m by unfold n m; omega)
    congr 1
    linarith
  change (∫ y:F in closedBall 0 r,f y)=_
  change (∫ x:F in closedBall 0 r,f x)=∫ θ:sphere (0:F) 1,(∫ t:ℝ in (0:ℝ)..r,t^n*f (t•(θ:F))) ∂(volume:Measure F).toSphere at hEq
  rw [hEq]
  simp_rw [hRay]
  rw [MeasureTheory.integral_const,smul_eq_mul,Measure.toSphere_real_apply_univ,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0:F) 1]

/-- A positive-dimensional Haar ball and its closure have the same
radial power integral, including radius zero. -/
theorem ball_closedBall_haar_radial_power_moment (hd:0<Module.finrank ℝ F)
    (k:ℕ) (r:ℝ) :
    (∫ x:F in ball 0 r,‖x‖^k)=∫ x:F in closedBall 0 r,‖x‖^k := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos hd
  have hAE : closedBall (0:F) r =ᵐ[(volume:Measure F)] ball 0 r := by
    rw [ae_eq_set]
    constructor
    · rw [closedBall_sdiff_ball,Measure.addHaar_sphere volume (0:F) r]
    · rw [sdiff_eq_empty.mpr ball_subset_closedBall,measure_empty]
  rw [Measure.restrict_congr_set hAE]

/-- Exact normalized Haar radial power moment on the closed annulus.
For k=0 this agrees with the normalized Haar volume formula; for k=2
it gives the exact transverse quadratic moment of a calibrated annulus. -/
theorem radialAnnulus_normalized_haar_power_moment (hd:0<Module.finrank ℝ F)
    (k:ℕ) {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    (∫ x:F in radialAnnulus a b,‖x‖^k) /
      (volume:Measure F).real (closedBall (0:F) 1) =
      ((Module.finrank ℝ F:ℝ)/((Module.finrank ℝ F:ℝ)+k)) *
        (b^(Module.finrank ℝ F+k)-a^(Module.finrank ℝ F+k)) := by
  let V := (volume:Measure F).real (closedBall (0:F) 1)
  let m := Module.finrank ℝ F
  have hV : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos volume (0:F) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hsub : ball (0:F) a⊆closedBall 0 b :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hab)
  have hi : IntegrableOn (fun y:F=>‖y‖^k) (closedBall 0 b) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  rw [radialAnnulus_eq_closedBall_sdiff_ball,setIntegral_sdiff measurableSet_ball hi hsub,
    ball_closedBall_haar_radial_power_moment hd k a,
    closedBall_haar_radial_power_moment hd k (ha.trans hab),
    closedBall_haar_radial_power_moment hd k ha]
  change (((m:ℝ)*V)*(b^(m+k)/((m:ℝ)+k))-((m:ℝ)*V)*(a^(m+k)/((m:ℝ)+k)))/V=_
  have hm0 : (0:ℝ)<m := by exact_mod_cast hd
  have hm : (m:ℝ)+k≠0 := by positivity
  field_simp [hV.ne',hm]
  ring

/-- Specialization to the actual moving transverse space, whose dimension
is exactly d−1. -/
theorem transverse_radialAnnulus_normalized_haar_power_moment
    (e:F) (he:‖e‖=1) (hd:2≤Module.finrank ℝ F)
    (k:ℕ) {a b:ℝ} (ha:0≤a) (hab:a≤b) :
    let m := Module.finrank ℝ F-1
    (∫ x:(ℝ∙e)ᗮ in radialAnnulus a b,‖x‖^k) /
      (volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) =
      ((m:ℝ)/((m:ℝ)+k))*(b^(m+k)-a^(m+k)) := by
  dsimp only
  have hdim := transverse_finrank_sub_one e he
  have hpos : 0<Module.finrank ℝ (ℝ∙e)ᗮ := by omega
  rw [radialAnnulus_normalized_haar_power_moment hpos k ha hab,hdim]

end OutwardTopGraph
#print axioms OutwardTopGraph.closedBall_haar_radial_power_moment
#print axioms OutwardTopGraph.ball_closedBall_haar_radial_power_moment
#print axioms OutwardTopGraph.radialAnnulus_normalized_haar_power_moment
#print axioms OutwardTopGraph.transverse_radialAnnulus_normalized_haar_power_moment
