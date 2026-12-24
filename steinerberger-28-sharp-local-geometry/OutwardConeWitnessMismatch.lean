/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessFibers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rounded_horizontal_norm_le {A:ℝ} {z:ℝ} {y:E} (hx:(z,y)∈roundedBody A) : ‖y‖≤1 := by
  by_contra! hn
  have hn0 : 0<‖y‖ := by linarith
  let θ := ‖y‖⁻¹ • y
  have hθ : ‖θ‖=1 := by
    unfold θ
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn0.le),inv_mul_cancel₀ hn0.ne']
  have h := rounded_support A 0 θ (by rw [hθ]; norm_num) (by simp) hx
  change 0*z+⟪θ,y⟫_ℝ≤1 at h
  unfold θ at h
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  simp only [zero_mul,zero_add] at h
  have he : ‖y‖⁻¹*‖y‖^2=‖y‖ := by field_simp
  rw [he] at h
  exact (not_le_of_gt hn) h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rounded_boundary_vertical_zero {A:ℝ} (hA:0<A) {z:ℝ} {y:E}
    (hy:‖y‖=1) (hx:(z,y)∈roundedBody A) : z=0 := by
  by_contra hz
  let t := min (1/2:ℝ) (min (1/(2*A)) (|z|/2))
  have ht : 0<t := by
    unfold t
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t≤1/2 := min_le_left _ _
  have htA : t≤1/(2*A) := (min_le_right _ _).trans (min_le_left _ _)
  have htz : t≤|z|/2 := (min_le_right _ _).trans (min_le_right _ _)
  let s := Real.sqrt (1-t^2)
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=1-t^2 := Real.sq_sqrt (by nlinarith)
  have hs1 : s≤1 := by nlinarith
  have hb : 1-s≤t^2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hnorm : ‖s•y‖=s := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,hy,mul_one]
  have hsupport (r:ℝ) (hr:r=t ∨ r= -t) : r*z+s≤1 := by
    have hh : r^2+‖s•y‖^2≤1 := by rw [hnorm]; rcases hr with rfl|rfl <;> nlinarith only [hs2]
    have hrA : r*A≤1 := by
      rcases hr with rfl|rfl
      · have hm := (le_div_iff₀ (by positivity : 0<2*A)).1 htA
        nlinarith only [hm]
      · nlinarith [mul_nonneg ht.le hA.le]
    have H := rounded_support A r (s•y) hh hrA hx
    change r*z+⟪s•y,y⟫_ℝ≤1 at H
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hy] at H
    simpa using H
  have htar : t*|z|≤t^2 := by
    by_cases hzp:0≤z
    · rw [abs_of_nonneg hzp]
      linarith only [hsupport t (Or.inl rfl),hb]
    · rw [abs_of_nonpos (le_of_not_ge hzp)]
      linarith only [hsupport (-t) (Or.inr rfl),hb]
  have hh := le_of_mul_le_mul_left (show t*|z|≤t*t by nlinarith only [htar]) ht
  nlinarith only [hh,htz,ht]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual full symmetric difference, including the horizontal boundary,
lies in the cone patch, whose vertical thickness is O(h). -/
theorem eventually_cone_mismatch_cylinder {c T:ℝ} (hc:0<c) (hc2:2<c^2)
    (hT:c+Real.sqrt (c^2-2)<T) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let K := calibratedConeWitness (E:=E) c h
    (K\ballSquared 1)∪(ballSquared 1\K) ⊆
      Icc (1-h*(c*T+T^2)) (1+h) ×ˢ closedBall (0:E) (Real.sqrt h*T) := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  have hX : ∀ᶠ h:ℝ in 𝓝[>] 0, coneRootScaled c h<T :=
    ((cone_root_scaled_tendsto c).mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hT)
  filter_upwards [eventually_cone_diff_fiber (E:=E) hc hc2, eventually_calibrated_witness (E:=E) hc hc2,
    eventually_cone_parameters hc hc2,hp,hX] with h hf Hw H hh hX'
  dsimp only at H Hw ⊢
  rcases H with ⟨hR,hR1,hS,hunit,hq0,hqa,hjoin,hslope⟩
  let K := calibratedConeWitness (E:=E) c h
  rintro ⟨z,y⟩ hx
  have hyn : ‖y‖≤1 := by
    rcases hx with hx|hx
    · exact rounded_horizontal_norm_le hx.1.1
    · have hB := hx.1
      change z^2+‖y‖^2≤(1:ℝ)^2 at hB
      nlinarith [norm_nonneg y]
  have hy : ‖y‖<1 := by
    by_contra! hn
    have he : ‖y‖=1 := le_antisymm hyn hn
    rcases hx with hx|hx
    · have hz := rounded_boundary_vertical_zero (inv_pos.mpr hS) he hx.1.1
      apply hx.2
      change z^2+‖y‖^2≤(1:ℝ)^2
      simp [hz,he]
    · have hb := hx.1
      change z^2+‖y‖^2≤(1:ℝ)^2 at hb
      have hz : z=0 := by rw [he] at hb; nlinarith
      apply hx.2
      refine ⟨ball_subset_rounded _ hx.1,?_⟩
      change z+coneSlope c h*‖y‖≤1+h
      simpa [hz,he] using hqa
  have hf' := (hf y hy z).mp hx
  let s := Real.sqrt (1-‖y‖^2)
  let a := top K y
  change z∈Ioc (min s a) (max s a) at hf'
  have hyR : ‖y‖≤coneRootRadius c h := by
    by_contra! hn
    have he := Hw.2.2.2.2.1 y hn.le hy
    change a=s at he
    rw [he,min_self,max_self] at hf'
    exact (not_le_of_gt hf'.1) hf'.2
  have hyT : ‖y‖≤Real.sqrt h*T := hyR.trans (mul_le_mul_of_nonneg_left hX'.le (Real.sqrt_nonneg h))
  have hT0 : 0<T := by linarith [Real.sqrt_nonneg (c^2-2)]
  have hy2 : ‖y‖^2≤h*T^2 := by
    have hm := pow_le_pow_left₀ (norm_nonneg y) hyT 2
    rwa [mul_pow,Real.sq_sqrt hh.le] at hm
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2+‖y‖^2=1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]
    ring
  have hs1 : s≤1 := by nlinarith
  have hslo : 1-‖y‖^2≤s := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have he := Hw.2.2.2.1 y hyR
  change a=1+h-coneSlope c h*‖y‖ at he
  have ha1 : a≤1+h := by linarith [mul_nonneg hq0 (norm_nonneg y)]
  have halo : 1-h*(c*T)≤a := by
    have hmul := mul_le_mul_of_nonneg_left hyT hq0
    have heq : coneSlope c h*(Real.sqrt h*T)=h*(c*T) := by
      unfold coneSlope
      rw [show c*Real.sqrt h*(Real.sqrt h*T)=c*(Real.sqrt h)^2*T by ring,Real.sq_sqrt hh.le]
      ring
    rw [heq] at hmul
    linarith
  constructor
  · constructor
    · apply (le_min _ _).trans hf'.1.le
      · nlinarith [mul_nonneg hh.le (mul_nonneg hc.le hT0.le)]
      · nlinarith [mul_nonneg hh.le (sq_nonneg T)]
    · exact hf'.2.trans (max_le (by linarith) ha1)
  · simpa only [mem_closedBall,dist_zero_right] using hyT

end OutwardTopGraph
#print axioms OutwardTopGraph.rounded_horizontal_norm_le
#print axioms OutwardTopGraph.rounded_boundary_vertical_zero
#print axioms OutwardTopGraph.eventually_cone_mismatch_cylinder
