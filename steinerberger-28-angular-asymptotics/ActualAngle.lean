import GenericSphereHeight
import HeightEven

noncomputable section
open MeasureTheory Set Metric DistanceVariancePolar VarianceSphereHeight
open scoped ENNReal InnerProductSpace

namespace ActualSphereAngle
variable {n : ℕ}

theorem height_two_four_six (hn : 2 ≤ n) :
    (∫ x : Space n, x.snd^2 ∂sphereAmbientLaw (Space n)) = 1/(n+1:ℝ) ∧
    (∫ x : Space n, x.snd^4 ∂sphereAmbientLaw (Space n)) = 3/((n+1:ℝ)*(n+3)) ∧
    (∫ x : Space n, x.snd^6 ∂sphereAmbientLaw (Space n)) = 15/((n+1:ℝ)*(n+3)*(n+5)) := by
  let _ : IsProbabilityMeasure (sphereAmbientLaw (Space n)) := sphereAmbientLaw_probability _
  have hc : sphereHeightConstant n * SphereEvenMoment.weighted n 0 = 1 := by
    have h := sphere_height_monomial hn 0
    change (∫ x : Space n, x.snd^0 ∂sphereAmbientLaw (Space n)) =
      sphereHeightConstant n * SphereEvenMoment.weighted n 0 at h
    simpa only [pow_zero, MeasureTheory.integral_const, probReal_univ, one_smul] using h.symm
  rw [sphere_height_monomial hn 2, sphere_height_monomial hn 4, sphere_height_monomial hn 6]
  exact SphereEvenMoment.normalized_two_four_six hn hc

theorem sphere_inner_moment_eq_height {x : Space n} (hx : ‖x‖=1) (k : ℕ) :
    (∫ z : Space n, ⟪x,z⟫_ℝ^k ∂sphereAmbientLaw (Space n)) =
      ∫ z : Space n, z.snd^k ∂sphereAmbientLaw (Space n) := by
  let y := axis n 1
  have hy : ‖y‖ = 1 := by simp [y, norm_axis]
  let L : Space n ≃ₗᵢ[ℝ] Space n :=
    (Submodule.span ℝ ({x-y} : Set (Space n))).orthogonal.reflection
  have hL : L x = y := Submodule.reflection_sub (hx.trans hy.symm)
  have h := integral_map (μ := sphereAmbientLaw (Space n)) L.continuous.measurable.aemeasurable
    (f := fun z => ⟪L x,z⟫_ℝ^k) ((by fun_prop : Continuous (fun z => ⟪L x,z⟫_ℝ^k)).aestronglyMeasurable)
  rw [sphereAmbientLaw_rotation] at h
  simp_rw [L.inner_map_map] at h
  rw [hL] at h
  rw [show y = axis n 1 from rfl] at h
  simpa only [axis_inner, one_mul] using h.symm

def σ (n : ℕ) : Measure (Space n) := sphereAmbientLaw (Space n)
def angle (p : Space n × Space n) : ℝ := ⟪p.1,p.2⟫_ℝ
def angleLaw (n : ℕ) : Measure ℝ := ((σ n).prod (σ n)).map angle

theorem ae_angle_le_one (n : ℕ) : ∀ᵐ p ∂((σ n).prod (σ n)), |angle p| ≤ 1 := by
  let _ : IsProbabilityMeasure (σ n) := sphereAmbientLaw_probability _
  have hunit := sphereAmbientLaw_ae_unit (Space n)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hunit,
    measurePreserving_snd.quasiMeasurePreserving.ae hunit] with p hp hq
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hp,hq,mul_one])

theorem ae_angleLaw_le_one (n : ℕ) : ∀ᵐ z ∂angleLaw n, |z| ≤ 1 := by
  unfold angleLaw
  have hm : Measurable (angle (n:=n)) := by unfold angle; fun_prop
  exact (ae_map_iff hm.aemeasurable (measurableSet_Iic.preimage continuous_abs.measurable)).2
    (ae_angle_le_one n)

theorem angleLaw_probability (n : ℕ) : IsProbabilityMeasure (angleLaw n) := by
  let _ : IsProbabilityMeasure (σ n) := sphereAmbientLaw_probability _
  have hm : Measurable (angle (n:=n)) := by unfold angle; fun_prop
  exact Measure.isProbabilityMeasure_map hm.aemeasurable

theorem angleLaw_symmetric (n : ℕ) : (angleLaw n).map (fun x => -x) = angleLaw n := by
  unfold angleLaw
  have hm : Measurable (angle (n:=n)) := by unfold angle; fun_prop
  rw [Measure.map_map measurable_neg hm]
  exact sphere_product_inner_symmetric (Space n)

theorem angleLaw_moment_eq_height (n k : ℕ) :
    (∫ z : ℝ, z^k ∂angleLaw n) = ∫ z : Space n, z.snd^k ∂σ n := by
  let _ : IsProbabilityMeasure (σ n) := sphereAmbientLaw_probability _
  have hcont : Continuous (angle (n:=n)) := by unfold angle; fun_prop
  have hi : Integrable (fun p : Space n × Space n => angle p^k) ((σ n).prod (σ n)) := by
    apply (integrable_const (1:ℝ)).mono' (hcont.pow k).aestronglyMeasurable
    filter_upwards [ae_angle_le_one n] with p hp
    rw [Real.norm_eq_abs]
    change |angle p ^ k| ≤ 1
    rw [abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hp k
  unfold angleLaw
  rw [integral_map hcont.measurable.aemeasurable ((by fun_prop : Continuous (fun z : ℝ => z^k)).aestronglyMeasurable),
    integral_prod _ hi]
  have h : (fun x : Space n => ∫ y : Space n, angle (x,y)^k ∂σ n) =ᵐ[σ n]
      fun _ => ∫ y : Space n, y.snd^k ∂σ n := by
    filter_upwards [sphereAmbientLaw_ae_unit (Space n)] with x hx
    exact sphere_inner_moment_eq_height hx k
  rw [integral_congr_ae h]
  simp

theorem angleLaw_two_four_six (hn : 2 ≤ n) :
    (∫ x : ℝ, x^2 ∂angleLaw n) = 1/(n+1:ℝ) ∧
    (∫ x : ℝ, x^4 ∂angleLaw n) = 3/((n+1:ℝ)*(n+3)) ∧
    (∫ x : ℝ, x^6 ∂angleLaw n) = 15/((n+1:ℝ)*(n+3)*(n+5)) := by
  simpa only [angleLaw_moment_eq_height, σ] using height_two_four_six hn

#print axioms angleLaw_two_four_six
#print axioms ae_angleLaw_le_one
#print axioms angleLaw_probability
#print axioms angleLaw_symmetric
end ActualSphereAngle
