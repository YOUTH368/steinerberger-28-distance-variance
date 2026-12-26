import FourNativeSlice08

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set Metric
open scoped ENNReal
open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal RealInnerProductSpace
open MeasureTheory Set intervalIntegral Metric
open scoped ENNReal Pointwise
open MeasureTheory Set
open scoped BigOperators
open scoped ENNReal NNReal
open Filter
open scoped Topology
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Classical
open scoped Laplacian Topology ENNReal
open MeasureTheory Set Metric Filter intervalIntegral
open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace ENNReal

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ENNReal Topology Laplacian
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

noncomputable def rayLengthLower (e z : Space) : ℝ :=
  2*inward e z-(inward e z)^2

theorem sphere_integral_rayLengthLower_axis :
    (∫ z : Space, rayLengthLower (axis 1) z ∂normalizedSphereFour) =
      4/(3*Real.pi)-1/8 := by
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  let f := rayLengthLower (axis 1)
  have hf : Continuous f := by unfold f rayLengthLower inward; fun_prop
  have hI : Integrable f σ := by
    apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have h1 : ‖axis 1‖ = 1 := by simpa using norm_axis 1
    have hT := (abs_real_inner_le_norm (axis 1) z).trans (by rw [h1,hz,mul_one])
    have hg0 : 0 ≤ inward (axis 1) z := le_max_left _ _
    have hg1 : inward (axis 1) z ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp hT).1])
    have hp : 0 ≤ f z := by
      unfold f rayLengthLower
      nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    rw [Real.norm_of_nonneg hp]
    unfold f rayLengthLower
    nlinarith [sq_nonneg (1-inward (axis 1) z)]
  have hI' : Integrable (fun z : Space => f (-z)) σ := by
    let L : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
    have hh : Integrable f (σ.map L) := by
      rw [show σ.map L = σ from normalized_sphere_four_invariant L]
      exact hI
    exact (integrable_map_measure hf.aestronglyMeasurable L.continuous.measurable.aemeasurable).mp hh
  have hU (z : Space) : f z + f (-z) = 2*|z.snd|-z.snd^2 := by
    unfold f rayLengthLower inward
    rw [axis_inner,axis_inner]
    simp only [one_mul,WithLp.neg_snd,neg_neg]
    rcases le_total z.snd 0 with hz | hz
    · rw [max_eq_right (neg_nonneg.mpr hz),max_eq_left hz,abs_of_nonpos hz]
      ring
    · rw [max_eq_left (neg_nonpos.mpr hz),max_eq_right hz,abs_of_nonneg hz]
      ring
  have h₁ : Integrable (fun z : Space => |z.snd|) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    rw [Real.norm_eq_abs, abs_abs]
    have hq := WithLp.prod_norm_sq_eq_of_L2 z
    rw [hz, Real.norm_eq_abs] at hq
    nlinarith [abs_nonneg z.snd, sq_nonneg ‖z.fst‖]
  have h₂ : Integrable (fun z : Space => z.snd^2) σ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq := WithLp.prod_norm_sq_eq_of_L2 z
    rw [hz, Real.norm_eq_abs, sq_abs] at hq
    nlinarith [sq_nonneg ‖z.fst‖]
  have he : (∫ z : Space, f z+f (-z) ∂σ) = ∫ z : Space, 2*|z.snd|-z.snd^2 ∂σ := by
    simp_rw [hU]
  rw [MeasureTheory.integral_add hI hI',show (∫ z : Space, f (-z) ∂σ) = ∫ z : Space, f z ∂σ
    from sphere_reflect_integral f hf,
    MeasureTheory.integral_sub (h₁.const_mul 2) h₂, MeasureTheory.integral_const_mul,
    show (∫ z : Space, |z.snd| ∂σ) = 4/(3*Real.pi) from sphere_height_abs,
    show (∫ z : Space, z.snd^2 ∂σ) = 1/4 from sphere_height_square] at he
  change (∫ z : Space, f z ∂σ) = _
  linarith

theorem regularized_inverse_cube_unit_ball_axis {ε r : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 ≤ kernelAverage normalizedBallFour (radialPower ε (-3/2)) (r • axis 1) := by
  let e := axis 1
  let x := r • e
  let G := rayLengthLower e
  let B := ball (0:Space) 1
  let K (y : Space) := radialPower ε (-3/2) (x-y)
  let F := B.indicator K
  have hK : Continuous K := (radialPower_smooth ε (-3/2) he).continuous.comp (by fun_prop)
  have hI : Integrable F (volume : Measure Space) := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).2
    exact (hK.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hI' := hI.comp_add_left x
  have hP := (integrable_polar_volume_iff (fun y : Space => F (x+y))).mp hI'
  let ρ := Measure.volumeIoiPow (Module.finrank ℝ Space-1)
  let σA := (volume : Measure Space).toSphere
  let A (z : sphere (0:Space) 1) (t : Ioi (0:ℝ)) := F (x+t.1 • z.1)
  have hPa : Integrable (fun q : sphere (0:Space) 1 × Ioi (0:ℝ) => A q.1 q.2)
      (σA.prod ρ) := hP
  have hOuter : Integrable (fun z : sphere (0:Space) 1 => ∫ t, A z t ∂ρ) σA :=
    hPa.integral_prod_left
  have hG : Continuous G := by unfold G rayLengthLower inward; fun_prop
  have hGi : Integrable (fun z : sphere (0:Space) 1 => (9/10:ℝ)*(G z.1-1/100)) σA := by
    apply (integrable_const (2:ℝ)).mono' (by unfold G rayLengthLower inward; fun_prop)
    refine Filter.Eventually.of_forall fun z => ?_
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have ht := (abs_real_inner_le_norm e z.1).trans (by rw [he',hz,mul_one])
    have hg0 : 0 ≤ inward e z.1 := le_max_left _ _
    have hg1 : inward e z.1 ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp ht).1])
    have hp : 0 ≤ G z.1 := by unfold G rayLengthLower; nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    have hq : G z.1 ≤ 1 := by unfold G rayLengthLower; nlinarith [sq_nonneg (1-inward e z.1)]
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  have hLocal : ∀ᵐ z ∂σA, (9/10:ℝ)*(G z.1-1/100) ≤ ∫ t, A z t ∂ρ := by
    filter_upwards [hPa.prod_right_ae] with z hzI
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have hIreal : IntegrableOn (fun t : ℝ => t^3*F (x+t • z.1)) (Ioi (0:ℝ)) := by
      apply (integrable_radial_four_iff _).1
      simpa only [A,ρ,finrank_space,Nat.reduceSub] using hzI
    have hrewrite : (∫ t, A z t ∂ρ) = ∫ t : ℝ in Ioi 0, t^3*F (x+t • z.1) := by
      unfold A ρ
      rw [finrank_space]; norm_num only [Nat.reduceSub]
      exact integral_radial_four (fun t => F (x+t • z.1))
    rw [hrewrite]
    let T := Ioo (1/100:ℝ) (G z.1)
    have hTi : Integrable (T.indicator fun _ => (9/10:ℝ)) (volume.restrict (Ioi 0)) := by
      apply (integrable_indicator_iff measurableSet_Ioo).2
      refine integrableOn_const ?_ (by simp)
      rw [Measure.restrict_apply measurableSet_Ioo]
      exact ((measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top).ne
    have hTcol : (∫ t : ℝ in Ioi (0:ℝ), T.indicator (fun _ => (9/10:ℝ)) t) =
        (9/10:ℝ)*max (G z.1-1/100) 0 := by
      have hsub : T ⊆ Ioi (0:ℝ) := fun t ht => mem_Ioi.mpr (by have ht' := ht.1; linarith)
      rw [MeasureTheory.integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal',mul_comm]
    calc
      _ ≤ (9/10:ℝ)*max (G z.1-1/100) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ = _ := hTcol.symm
      _ ≤ _ := by
        apply integral_mono_ae hTi hIreal
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        by_cases h : t ∈ T
        · rw [indicator_of_mem h]
          have htG : t < G z.1 := h.2
          have hg : 0 < inward e z.1 := by
            have h0 : 0 ≤ inward e z.1 := le_max_left _ _
            by_contra! hn
            have hzero : inward e z.1 = 0 := le_antisymm hn h0
            unfold G rayLengthLower at htG
            rw [hzero] at htG
            linarith
          have htReal : 0 < -⟪e,z.1⟫ := by
            unfold inward at hg
            by_contra! hh
            rw [max_eq_left hh] at hg
            linarith
          have hmem : x+t • z.1 ∈ B := by
            change x+t • z.1 ∈ ball 0 1
            rw [mem_ball,dist_zero_right]
            apply short_inward_ray_mem_unit_ball he' hz hr0 hr1 ht0 (t:=-⟪e,z.1⟫) rfl
            unfold G rayLengthLower inward at htG
            rwa [max_eq_right htReal.le] at htG
          rw [show F (x+t • z.1) = K (x+t • z.1) from indicator_of_mem hmem _]
          unfold K radialPower
          rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hz,mul_one]
          exact regularized_radial_density_lower he heU h.1.le
        · rw [indicator_of_notMem h]
          apply mul_nonneg (pow_nonneg ht0.le _)
          unfold F K radialPower
          exact indicator_nonneg (fun y _ => Real.rpow_nonneg (by positivity) _) _
  have hB : (∫ z : sphere (0:Space) 1, (9/10:ℝ)*(G z.1-1/100) ∂σA) ≤
      ∫ y : Space, F y := by
    have h := integral_mono_ae hGi hOuter hLocal
    rw [← MeasureTheory.integral_prod _ hPa] at h
    change _ ≤ ∫ q : sphere (0:Space) 1 × Ioi (0:ℝ), F (x+q.2.1 • q.1.1)
      ∂((volume : Measure Space).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space-1))) at h
    rw [← integral_polar_volume (fun y : Space => F (x+y)), integral_add_left_eq_self] at h
    exact h
  let σ := normalizedSphereFour
  let _ : IsProbabilityMeasure σ := normalized_sphere_four_probability
  have hGa : Integrable G σ := by
    apply (integrable_const (1:ℝ)).mono' hG.aestronglyMeasurable
    filter_upwards [normalized_sphere_four_ae_unit] with z hz
    have he' : ‖e‖ = 1 := by simpa [e] using norm_axis 1
    have ht := (abs_real_inner_le_norm e z).trans (by rw [he',hz,mul_one])
    have hg0 : 0 ≤ inward e z := le_max_left _ _
    have hg1 : inward e z ≤ 1 := max_le (by norm_num) (by linarith [(abs_le.mp ht).1])
    have hp : 0 ≤ G z := by unfold G rayLengthLower; nlinarith [mul_nonneg hg0 (sub_nonneg.mpr hg1)]
    rw [Real.norm_of_nonneg hp]
    unfold G rayLengthLower
    nlinarith [sq_nonneg (1-inward e z)]
  have hEq :
      (∫ z : sphere (0:Space) 1, (9/10:ℝ)*(G z.1-1/100) ∂σA) =
      2*Real.pi^2*((9/10:ℝ)*(4/(3*Real.pi)-1/8-1/100)) := by
    rw [show σA = (volume : Measure Space).toSphere from rfl,
      sphere_integral_from_normalized (fun x => (9/10:ℝ)*(G x-1/100)) (by fun_prop), MeasureTheory.integral_const_mul]
    change 2*Real.pi^2*((9/10:ℝ)*(∫ z, G z-1/100 ∂σ)) = _
    rw [MeasureTheory.integral_sub hGa (integrable_const _),
      show (∫ z : Space, G z ∂σ) = 4/(3*Real.pi)-1/8 from sphere_integral_rayLengthLower_axis]
    simp
  rw [hEq] at hB
  have hv : 0 < Real.pi^2/2 := by positivity
  have ht := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hv.le)
  have hQ : 1 < (36/10:ℝ)*(4/(3*Real.pi)-1/8-1/100) := by
    have hπ := Real.pi_lt_d4
    have hi : (4:ℝ)/(3*3.1416) ≤ 4/(3*Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  unfold kernelAverage
  rw [normalizedBallFour,MeasureTheory.integral_smul_measure,← MeasureTheory.integral_indicator isOpen_ball.measurableSet]
  change 1 ≤ (ENNReal.ofReal (Real.pi^2/2))⁻¹.toReal * (∫ y : Space, F y)
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofReal hv.le]
  have hR : (Real.pi^2/2)⁻¹ *
      (2*Real.pi^2*((9/10:ℝ)*(4/(3*Real.pi)-1/8-1/100))) =
      (36/10:ℝ)*(4/(3*Real.pi)-1/8-1/100) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hR] at ht
  exact (hQ.le.trans ht)

end VarianceDFour
#print axioms VarianceDFour.regularized_inverse_cube_unit_ball_axis

open MeasureTheory Set
open scoped ENNReal
namespace VarianceDFour

theorem cap_restrict_balanced_decomposition {X : Type*} [MeasurableSpace X]
    {μ ν cap : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : Set X} (hB : MeasurableSet B) (hμc : μ ≤ cap) (hν : ν = cap.restrict B)
    (hne : μ ≠ ν) :
    ∃ η ρ : Measure X, η ≤ ν ∧ ρ ≤ μ ∧
      (∀ᵐ x ∂η, x ∈ B) ∧ (∀ᵐ x ∂ρ, x ∉ B) ∧
      η univ = ρ univ ∧ η ≠ 0 ∧
      ∀ f : X → ℝ, Integrable f μ → Integrable f ν →
        (∫ x, f x ∂μ) - (∫ x, f x ∂ν) =
          (∫ x, f x ∂ρ) - (∫ x, f x ∂η) := by
  let α := μ.restrict B
  let ρ := μ.restrict Bᶜ
  let η := ν-α
  have hαρ : α + ρ = μ := Measure.restrict_add_restrict_compl hB
  have hαν : α ≤ ν := by rw [hν]; exact Measure.restrict_mono_measure hμc B
  have hηα : η + α = ν := Measure.sub_add_cancel_of_le hαν
  have hη : η ≤ ν := Measure.sub_le
  have hρ : ρ ≤ μ := Measure.restrict_le_self
  have hmass : η univ = ρ univ := by
    have h₁ := congrArg (fun γ : Measure X => γ.real univ) hαρ
    have h₂ := congrArg (fun γ : Measure X => γ.real univ) hηα
    have hηfin : η univ ≠ ∞ := ((hη univ).trans_lt (measure_lt_top ν _)).ne
    have hρfin : ρ univ ≠ ∞ := ((hρ univ).trans_lt (measure_lt_top μ _)).ne
    have hαfin : α univ ≠ ∞ := ((hαν univ).trans_lt (measure_lt_top ν _)).ne
    simp only [measureReal_def,Measure.add_apply,ENNReal.toReal_add hαfin hρfin,
      ENNReal.toReal_add hηfin hαfin, measure_univ,ENNReal.toReal_one] at h₁ h₂
    apply (ENNReal.toReal_eq_toReal_iff' hηfin hρfin).mp
    linarith
  have hη0 : η ≠ 0 := by
    intro hzero
    have hρ0 : ρ = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [← hmass,hzero]
      simp
    apply hne
    rw [hρ0,add_zero] at hαρ
    rw [hzero,zero_add] at hηα
    exact hαρ.symm.trans hηα
  refine ⟨η,ρ,hη,hρ,?_,?_,hmass,hη0,?_⟩
  · apply ae_mono hη
    rw [hν]
    exact ae_restrict_mem hB
  · exact ae_restrict_mem hB.compl
  · intro f hμf hνf
    have hαf := hνf.mono_measure hαν
    have hρf := hμf.mono_measure hρ
    have hηf := hνf.mono_measure hη
    rw [← hαρ,← hηα,MeasureTheory.integral_add_measure hαf hρf,
      MeasureTheory.integral_add_measure hηf hαf]
    ring

end VarianceDFour
#print axioms VarianceDFour.cap_restrict_balanced_decomposition

open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal
namespace VarianceDFour
open VarianceCut

noncomputable def capFour : ℝ≥0∞ := (ENNReal.ofReal (Real.pi^2/2))⁻¹

theorem normalized_ball_four_as_restrict :
    normalizedBallFour = (capFour • (volume : Measure Space)).restrict (ball 0 1) := by
  rw [normalizedBallFour,capFour,Measure.restrict_smul]

theorem normalizedBallFour_centered_capped : CenteredCappedLaw capFour normalizedBallFour := by
  have hM : (capFour • (volume : Measure Space)) (ball 0 1) = 1 := by
    have h := normalized_ball_four_probability.measure_univ
    rwa [normalized_ball_four_as_restrict,Measure.restrict_apply_univ] at h
  rw [normalized_ball_four_as_restrict]
  exact symmetric_cap_restrict_feasible capFour (ball 0 1) isOpen_ball.measurableSet 1
    (fun x hx => (show ‖x‖ < 1 by simpa only [mem_ball,dist_zero_right] using hx).le)
    (fun x => by simp [mem_ball,dist_zero_right]) hM

theorem normalized_ball_four_positive_part :
    (∫ x : Space, max (1/4-‖x‖^2) 0 ∂normalizedBallFour) = 1/192 := by
  rw [radial_integral_normalized_ball_four (fun t => max (1/4-t^2) 0)]
  have hf : Continuous (fun t : ℝ => t^3*max (1/4-t^2) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (0:ℝ) (1/2))
    (hf.intervalIntegrable (1/2) 1)]
  have h₁ : (∫ t in (0:ℝ)..(1/2), t^3*max (1/4-t^2) 0) =
      ∫ t in (0:ℝ)..(1/2), t^3*(1/4-t^2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    change t^3*max (1/4-t^2) 0 = _
    rw [max_eq_left (by nlinarith [ht.1,ht.2])]
  have h₂ : (∫ t in (1/2:ℝ)..1, t^3*max (1/4-t^2) 0) = 0 := by
    have heq : (∫ t in (1/2:ℝ)..1, t^3*max (1/4-t^2) 0) =
        ∫ _ in (1/2:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
      change t^3*max (1/4-t^2) 0 = 0
      rw [max_eq_right (by nlinarith [ht.1]),mul_zero]
    rw [heq,intervalIntegral.integral_zero]
  rw [h₁,h₂,add_zero]
  let F (t : ℝ) := t^4/16-t^6/6
  have hD (t : ℝ) : HasDerivAt F (t^3*(1/4-t^2)) t := by
    convert (((hasDerivAt_id t).pow 4).div_const 16).sub
      (((hasDerivAt_id t).pow 6).div_const 6) using 1 <;> try rfl
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    ((show Continuous (fun t : ℝ => t^3*(1/4-t^2)) by fun_prop).intervalIntegrable _ _)]
  norm_num [F]

theorem absolute_competing_law_mean_deficit_four
    (μ : Measure Space) (hμ : CenteredCappedLaw capFour μ) (hne : μ ≠ normalizedBallFour)
    (F : ℝ → ℝ) (hF : ∀ x : Space, distancePotential normalizedBallFour x = F (‖x‖^2))
    (hc : ConcaveOn ℝ (Ici 0) F)
    (hq : ConcaveOn ℝ (Icc 0 1) (fun s => F s + (1/64)*s^2)) :
    let δ := (∫ x : Space, ‖x‖^2 ∂μ) - 2/3
    let D := innerSpaceMean μ μ - innerSpaceMean normalizedBallFour normalizedBallFour
    let A := 2*(F 1-F 0)
    0 < δ ∧ D < A*δ ∧ D < A*δ-(1/32)*(δ/4-1/192) := by
  let ν := normalizedBallFour
  let hν : CenteredCappedLaw capFour ν := normalizedBallFour_centered_capped
  let _ := hμ.probability
  let _ := hν.probability
  let s (x : Space) := ‖x‖^2
  let A := 2*(F 1-F 0)
  let t (x : Space) := distancePotential ν x
  let B := ball (0:Space) 1
  have hsν : (∫ x, s x ∂ν) = 2/3 := by
    have h := radial_moment_normalized_ball_four 2
    norm_num at h
    exact h
  obtain ⟨η,ρ,hην,hρμ,hηB,hρB,hmass,hη0,hpert⟩ :=
    cap_restrict_balanced_decomposition (μ:=μ) (ν:=ν) (cap:=capFour • volume)
      (B:=B) isOpen_ball.measurableSet hμ.cap normalized_ball_four_as_restrict hne
  have hηfin : IsFiniteMeasure η := ⟨((hην univ).trans_lt (measure_lt_top ν _))⟩
  have hρfin : IsFiniteMeasure ρ := ⟨((hρμ univ).trans_lt (measure_lt_top μ _))⟩
  have hsη : ∀ᵐ x ∂η, s x < 1 := by
    filter_upwards [hηB] with x hx
    have hn : ‖x‖ < 1 := by simpa only [B,mem_ball,dist_zero_right] using hx
    dsimp [s]
    nlinarith [norm_nonneg x]
  have hsρ : ∀ᵐ x ∂ρ, 1 ≤ s x := by
    filter_upwards [hρB] with x hx
    have hn : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [B,mem_ball,dist_zero_right] using hx)
    dsimp [s]
    nlinarith [norm_nonneg x]
  let I := ∫ x : Space, 1-s x ∂η
  let O := ∫ x : Space, s x-1 ∂ρ
  have hIη : Integrable (fun x => 1-s x) η := (integrable_const _).sub (hν.h₂.mono_measure hην)
  have hOρ : Integrable (fun x => s x-1) ρ := (hμ.h₂.mono_measure hρμ).sub (integrable_const _)
  have hηpos : 0 < I := by
    have hSupp : Function.support (fun x : Space => 1-s x) =ᵐ[η] univ := by
      filter_upwards [hsη] with x hx
      apply propext
      change (1-s x ≠ 0) ↔ True
      exact iff_true_intro (sub_pos.mpr hx).ne'
    unfold I
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (hsη.mono fun _ hx => (sub_nonneg.mpr hx.le)) hIη, measure_congr hSupp]
    exact pos_iff_ne_zero.mpr (fun hz => hη0 (Measure.measure_univ_eq_zero.mp hz))
  have hρnn : 0 ≤ O := integral_nonneg_of_ae (hsρ.mono fun _ hx => sub_nonneg.mpr hx)
  have hδ : (∫ x : Space, s x ∂μ) - 2/3 = O+I := by
    have h := hpert s hμ.h₂ hν.h₂
    rw [hsν] at h
    dsimp [O,I]
    rw [MeasureTheory.integral_sub (hμ.h₂.mono_measure hρμ) (integrable_const _),
      MeasureTheory.integral_sub (integrable_const _) (hν.h₂.mono_measure hην)]
    simp only [MeasureTheory.integral_const,smul_eq_mul,measureReal_def,hmass,mul_one]
    linarith
  have hδp : 0 < (∫ x : Space, s x ∂μ) - 2/3 := by rw [hδ]; linarith
  have htμ : Integrable t μ := integrable_distancePotential μ ν hμ.firstMoment hν.firstMoment
  have htν : Integrable t ν := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have htη := htν.mono_measure hην
  have htρ := htμ.mono_measure hρμ
  have hNeg := distance_mean_deficit_strict μ ν hμ.firstMoment hν.firstMoment hne
  change innerSpaceMean μ μ - innerSpaceMean ν ν <
    2 * ((∫ x : Space, t x ∂μ) - (∫ x : Space, t x ∂ν)) at hNeg
  rw [hpert t htμ htν] at hNeg
  have hInInt : Integrable (fun x => 2*(F 1-t x)) η :=
    ((integrable_const _).sub htη).const_mul 2
  have hOutInt : Integrable (fun x => 2*(t x-F 1)) ρ :=
    (htρ.sub (integrable_const _)).const_mul 2
  have hpC : (∫ x : Space, 2*(t x-F 1) ∂ρ) + ∫ x : Space, 2*(F 1-t x) ∂η =
      2*((∫ x : Space,t x ∂ρ)-(∫ x : Space,t x ∂η)) := by
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub htρ (integrable_const _),
      MeasureTheory.integral_sub (integrable_const _) htη]
    simp only [MeasureTheory.integral_const,smul_eq_mul,measureReal_def,hmass]
    ring
  have hOutPt : ∀ᵐ x ∂ρ, 2*(t x-F 1) ≤ (A-(1/32)/4)*(s x-1) := by
    filter_upwards [hsρ] with x hx
    change 2*(distancePotential ν x-F 1) ≤ _
    rw [hF x]
    have hh := outward_corrected_secant hc hq hx
    dsimp only [A,s] at *
    nlinarith [mul_nonneg (show 0 ≤ (1/64:ℝ)-(1/32)/4 by norm_num) (sub_nonneg.mpr hx)]
  have hInPt : ∀ᵐ x ∂η, 2*(F 1-t x) ≤ A*(1-s x) := by
    filter_upwards [hsη] with x hx
    change 2*(F 1-distancePotential ν x) ≤ _
    rw [hF x]
    have hs0 : 0 ≤ s x := sq_nonneg _
    have hh := inward_corrected_secant hq hs0 hx.le
    dsimp only [A,s] at *
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hx.le)]

  have hOutRef := integral_mono_ae hOutInt (hOρ.const_mul (A-(1/32)/4)) hOutPt
  rw [MeasureTheory.integral_const_mul (A-(1/32)/4)] at hOutRef
  have hInBase := integral_mono_ae hInInt (hIη.const_mul A) hInPt
  rw [MeasureTheory.integral_const_mul A] at hInBase
  let g (x : Space) := max (1/4-s x) 0
  have hGν : Integrable g ν := by
    apply (integrable_const (1/4:ℝ)).mono' (by unfold g s; fun_prop)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    apply max_le
    · have h := sq_nonneg ‖x‖
      dsimp [s]
      linarith
    · norm_num
  have hInRefPt : ∀ᵐ x ∂η, 2*(F 1-t x) ≤
      (A-(1/32)/4)*(1-s x)+(1/32)*g x := by
    filter_upwards [hsη] with x hx
    change 2*(F 1-distancePotential ν x) ≤ _
    rw [hF x]
    have hs0 : 0 ≤ s x := sq_nonneg _
    have hh := inward_corrected_secant hq hs0 hx.le
    have hy : (1/4-s x)*(1-s x) ≤ g x := by
      unfold g
      by_cases h : 1/4-s x ≤ 0
      · rw [max_eq_right h]
        exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx.le)
      · rw [max_eq_left (le_of_not_ge h)]
        nlinarith [mul_nonneg (le_of_not_ge h) hs0]
    dsimp only [A,s] at *
    nlinarith
  have hInRef := integral_mono_ae hInInt
    ((hIη.const_mul (A-(1/32)/4)).add ((hGν.mono_measure hην).const_mul (1/32))) hInRefPt
  simp only [Pi.add_apply] at hInRef
  rw [MeasureTheory.integral_add (hIη.const_mul (A-(1/32)/4))
    ((hGν.mono_measure hην).const_mul (1/32)), MeasureTheory.integral_const_mul (A-(1/32)/4),
    MeasureTheory.integral_const_mul (1/32)] at hInRef
  have hGη := integral_mono_measure (f:=g) hην
    (Filter.Eventually.of_forall (fun _ => le_max_right _ _)) hGν
  rw [show (∫ x : Space, g x ∂ν) = 1/192 from normalized_ball_four_positive_part] at hGη
  have hBase : innerSpaceMean μ μ-innerSpaceMean ν ν < A*((∫ x,s x ∂μ)-2/3) := by
    rw [hδ]
    linarith only [hNeg,hpC,hOutRef,hInBase,hρnn]
  have hRef : innerSpaceMean μ μ-innerSpaceMean ν ν <
      A*((∫ x,s x ∂μ)-2/3)-(1/32)*(((∫ x,s x ∂μ)-2/3)/4-1/192) := by
    rw [hδ]
    linarith only [hNeg,hpC,hOutRef,hInRef,hGη]
  exact ⟨hδp,hBase,hRef⟩

end VarianceDFour

#print axioms VarianceDFour.absolute_competing_law_mean_deficit_four

open MeasureTheory Set Filter Metric
open scoped Laplacian Topology
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceCut

theorem regularized_inverse_cube_unit_ball {ε : ℝ}
    (he : 0 < ε) (heU : ε ≤ 1/1000000) {x : Space} (hx : ‖x‖ ≤ 1) :
    1 ≤ kernelAverage normalizedBallFour (radialPower ε (-3/2)) x := by
  let _ := normalized_ball_four_probability
  have he' : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have hnorm : ‖x‖ = ‖‖x‖ • axis 1‖ := by
    simp [norm_smul, he']
  rw [kernelAverage_radial normalizedBallFour _
    (radialPower_smooth ε (-3/2) he).continuous
    (by intro y z h; simp only [radialPower,h]) normalized_ball_four_invariant hnorm]
  exact regularized_inverse_cube_unit_ball_axis he heU (norm_nonneg _) hx

theorem normalized_ball_four_regularized_bilaplacian {ε : ℝ} (he : 0 < ε)
    (heU : ε ≤ 1/1000000) {x : Space} (hx : ‖x‖ ≤ 1) :
    (Δ (Δ (kernelAverage normalizedBallFour (radialPower ε (1/2))))) x ≤ -3 := by
  let ν := normalizedBallFour
  let _ := normalized_ball_four_probability
  have hν := normalizedBallFour_centered_capped
  rw [bilaplacian_regularized_norm_average ν ε he hν.firstMoment]
  have hi : Integrable (fun y : Space => (Δ (Δ (radialPower (E:=Space) ε (1/2)))) (x-y)) ν := by
    simp_rw [laplacian_squared_regularized_norm_exact ε he]
    exact (((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul
      (-((Module.finrank ℝ Space : ℝ)-1)*((Module.finrank ℝ Space : ℝ)-3))).sub
      ((integrable_negative_radial_translate ε he (-5/2) (by norm_num) x).const_mul
        (6*((Module.finrank ℝ Space : ℝ)-3)*ε))).sub
      ((integrable_negative_radial_translate ε he (-7/2) (by norm_num) x).const_mul (15*ε^2))
  have hp (y : Space) : (Δ (Δ (radialPower (E:=Space) ε (1/2)))) (x-y) ≤
      (-3:ℝ)*radialPower ε (-3/2) (x-y) := by
    rw [laplacian_squared_regularized_norm_exact ε he,finrank_space]
    have hh₁ := mul_nonneg he.le
      (Real.rpow_nonneg (show 0 ≤ ‖x-y‖^2+ε by positivity) (-5/2))
    have hh₂ := mul_nonneg (sq_nonneg ε)
      (Real.rpow_nonneg (show 0 ≤ ‖x-y‖^2+ε by positivity) (-7/2))
    unfold radialPower
    norm_num
    nlinarith
  have hh := integral_mono hi
    ((integrable_negative_radial_translate (μ:=ν) ε he (-3/2) (by norm_num) x).const_mul (-3)) hp
  rw [MeasureTheory.integral_const_mul] at hh
  have hk := regularized_inverse_cube_unit_ball he heU hx
  change 1 ≤ ∫ y : Space, radialPower ε (-3/2) (x-y) ∂ν at hk
  exact hh.trans (by linarith)

noncomputable def ballProfileFour (s : ℝ) : ℝ :=
    kernelAverage normalizedBallFour (fun w : Space => ‖w‖) (Real.sqrt s • axis 1)

theorem ballProfileFour_concave : ConcaveOn ℝ (Ici 0) ballProfileFour := by
  let _ := normalized_ball_four_probability
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  exact (strictConcaveOn_kernelAverage_norm_squared_radius (μ:=normalizedBallFour)
    normalizedBallFour_centered_capped.firstMoment (by rw [finrank_space])
    normalized_ball_four_invariant _ he).concaveOn

theorem ballProfileFour_quantitative :
    ConcaveOn ℝ (Icc 0 1) (fun s => ballProfileFour s+(1/64)*s^2) := by
  let _ := normalized_ball_four_probability
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  have ht : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n : ℕ in atTop, (1:ℝ)/((n:ℝ)+1) < 1/1000000 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  have hcurv := quantitative_potential_concavity_of_bilaplacian finrank_space normalizedBallFour
    normalizedBallFour_centered_capped.firstMoment normalized_ball_four_invariant _ he 3
    (hsmall.mono fun n hn x hx =>
      normalized_ball_four_regularized_bilaplacian (by positivity) hn.le hx)
  convert hcurv using 1
  norm_num [ballProfileFour]

theorem ballProfileFour_represents (x : Space) :
    distancePotential normalizedBallFour x = ballProfileFour (‖x‖^2) := by
  change kernelAverage normalizedBallFour (fun w : Space => ‖w‖) x = _
  unfold ballProfileFour
  rw [Real.sqrt_sq (norm_nonneg _)]
  have he : ‖axis 1‖ = 1 := by simpa using norm_axis 1
  exact kernelAverage_radial normalizedBallFour _ continuous_norm (fun h => h)
    normalized_ball_four_invariant (by
      simp [norm_smul, he])

end VarianceDFour
#print axioms VarianceDFour.ballProfileFour_quantitative

end NativeLow
