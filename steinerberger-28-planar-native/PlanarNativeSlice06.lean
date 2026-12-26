import PlanarNativeSlice05

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory Set
open Filter ProbabilityTheory
open scoped Topology
open MeasureTheory Set Metric
open scoped ENNReal

namespace VarianceCut

theorem capped_integral_ge_restrict_of_threshold
    {X : Type*} [MeasurableSpace X] {α ω : Measure X} [IsProbabilityMeasure α]
    (S : Set X) (hS : MeasurableSet S) [IsProbabilityMeasure (ω.restrict S)]
    (hcap : α ≤ ω) (f : X → ℝ) (τ : ℝ)
    (hfa : Integrable f α) (hfs : Integrable f (ω.restrict S))
    (hIn : ∀ x ∈ S, f x ≤ τ) (hOut : ∀ x ∉ S, τ ≤ f x) :
    (∫ x, f x ∂(ω.restrict S)) ≤ (∫ x, f x ∂α) := by
  let p (x : X) := f x - τ
  have hpA : Integrable p α := hfa.sub (integrable_const τ)
  have hpS : Integrable p (ω.restrict S) := hfs.sub (integrable_const τ)
  have hsplit := integral_add_compl hS hpA
  have hin :
      (∫ x, p x ∂(ω.restrict S)) ≤ (∫ x, p x ∂(α.restrict S)) := by
    have hn : 0 ≤ᵐ[ω.restrict S] fun x => -p x := by
      filter_upwards [ae_restrict_mem (μ := ω) hS] with x hx
      exact neg_nonneg.mpr (sub_nonpos.mpr (hIn x hx))
    have h := integral_mono_measure (Measure.restrict_mono (by rfl) hcap) hn hpS.neg
    simpa only [integral_neg, neg_le_neg_iff] using h
  have hout : 0 ≤ᵐ[α.restrict Sᶜ] p := by
    filter_upwards [ae_restrict_mem (μ := α) hS.compl] with x hx
    exact sub_nonneg.mpr (hOut x hx)
  have h0 := integral_nonneg_of_ae hout
  have hnorm (γ : Measure X) [IsProbabilityMeasure γ] (hf : Integrable f γ) :
      (∫ x, p x ∂γ) = (∫ x, f x ∂γ) - τ := by
    unfold p
    rw [integral_sub hf (integrable_const τ)]
    simp
  have hfA := hnorm α hfa
  have hfS := hnorm (ω.restrict S) hfs
  linarith only [hin, hsplit, h0, hfA, hfS]

theorem planar_ball_strict_of_secants_and_reference_moments
    {c : ℝ≥0∞} {α : Measure ℂ}
    (hα : CenteredCappedLaw c α)
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (T : ℝ)
    (hin : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖z‖^2 - 2 * distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) z ≤ T)
    (hout : ∀ z : ℂ, 1 < ‖z‖ →
      T ≤ ‖z‖^2 - 2 * distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) z)
    (hsecond : (∫ z : ℂ, ‖z‖^2 ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) = 1/2)
    (hmeanlo : 17/20 ≤ innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hmeanhi : innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) ≤ 91/100)
    (hne : α ≠ (c • (volume : Measure ℂ)).restrict (closedBall 0 1)) :
    pairDistanceVariance ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) <
      pairDistanceVariance α := by
  let S : Set ℂ := closedBall 0 1
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict S
  let _ : IsProbabilityMeasure α := hα.probability
  let _ : IsProbabilityMeasure ν := hν.probability
  let A : ℝ := ∫ z : ℂ, ‖z‖^2 ∂α
  let M := innerSpaceMean α α
  let m := innerSpaceMean ν ν
  change (∫ z : ℂ, ‖z‖^2 ∂ν) = 1/2 at hsecond
  change 17/20 ≤ m at hmeanlo
  change m ≤ 91/100 at hmeanhi
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hpA := integrable_distancePotential α ν hα.firstMoment hν.firstMoment
  have hpN := integrable_distancePotential ν ν hν.firstMoment hν.firstMoment
  have hlin := capped_integral_ge_restrict_of_threshold S isClosed_closedBall.measurableSet hα.cap
    (fun z : ℂ => ‖z‖^2 - 2 * distancePotential ν z) T (hα.h₂.sub (hpA.const_mul 2))
    (hν.h₂.sub (hpN.const_mul 2))
    (fun z hz => hin z (by simpa [S, mem_closedBall, dist_zero_right] using hz))
    (fun z hz => hout z (lt_of_not_ge (fun h => hz (by simpa [S, mem_closedBall, dist_zero_right] using h))))
  rw [integral_sub hν.h₂ (hpN.const_mul 2), integral_sub hα.h₂ (hpA.const_mul 2),
    integral_const_mul, integral_const_mul, hsecond] at hlin
  have hdef := distance_mean_deficit_strict α ν hα.firstMoment hν.firstMoment hne
  change M - m < _ at hdef
  have hdef' : M - m < A - 1/2 := by dsimp [A]; linarith
  change pairDistanceVariance ν < pairDistanceVariance α
  unfold pairDistanceVariance
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered,
    centered_pair_square α hα.firstMoment hα.h₂ hα.centered, hsecond]
  change 2 * (1/2) - m^2 < 2 * A - M^2
  by_cases hsmall : M + m ≤ 2
  · have hδ := capped_linear_cost_bathtub α (c • (volume : Measure ℂ)) S
      isClosed_closedBall.measurableSet hα.cap (fun z : ℂ => ‖z‖^2) 1 hα.h₂ hν.h₂
      (fun z hz => by have hh : ‖z‖ ≤ 1 := by simpa [S, mem_closedBall, dist_zero_right] using hz
                      nlinarith [norm_nonneg z])
      (fun z hz => by
        have hh : 1 < ‖z‖ := lt_of_not_ge (fun h => hz (by simpa [S, mem_closedBall, dist_zero_right] using h))
        nlinarith)
    have hδ' := hδ.1
    change (∫ z : ℂ, ‖z‖^2 ∂ν) ≤ A at hδ'
    rw [hsecond] at hδ'
    have hmul := mul_lt_mul_of_pos_right hdef' (show 0 < M+m by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ') (sub_nonneg.mpr hsmall)]
  · have h2 : MemLp (fun z : ℂ => ‖z‖) 2 α := by
      apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
      simpa [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast] using hα.h₂
    have hG := DistanceVarianceGini.gini_complex_centered α h2 hα.centered
    rw [centered_pair_square α hα.firstMoment hα.h₂ hα.centered] at hG
    change M^2 ≤ Real.pi^2/12 * (2*A) at hG
    have hpi : Real.pi^2 / 12 ≤ 121/147 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d4]
    have hsum : 2-m < M := by linarith
    have hx : M^2 ≤ (121/147) * (2*A) := hG.trans (mul_le_mul_of_nonneg_right hpi (by
      dsimp [A]; positivity))
    have hy : (2-m)^2 < M^2 := by nlinarith
    have hz : 0 ≤ (m-17/20)*((1+26/121)*(m+17/20)-4*(26/121)) :=
      mul_nonneg (by linarith) (by linarith)
    have hcmp : 1-m^2 < (26/121)*(2-m)^2 := by nlinarith
    linarith

end VarianceCut
#print axioms VarianceCut.planar_ball_strict_of_secants_and_reference_moments

open MeasureTheory Set Filter
open scoped Laplacian Topology ENNReal

namespace VarianceRadialCalculus

/-- A smooth radial function with Laplacian at most two in the plane,
after subtracting half the squared radius, decreases in radius. -/
theorem planar_radial_secants_of_laplacian (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f)
    (hrad : ∀ z : ℂ, f z = f (‖z‖ • (1 : ℂ))) (hΔ : ∀ z : ℂ, Δ f z ≤ 2) :
    ∀ r s : ℝ, 0 ≤ r → r ≤ s →
      f (s • (1 : ℂ)) - s^2/2 ≤ f (r • (1 : ℂ)) - r^2/2 := by
  let F (r : ℝ) := f (r • (1 : ℂ))
  let G (r : ℝ) := F r - r^2/2
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_id.smul contDiff_const)
  have hG : Differentiable ℝ G := (hF.differentiable (by norm_num)).sub
    (((differentiable_id.pow 2).div_const 2))
  have hfc : Continuous (deriv F) :=
    (hF.continuous_deriv (by norm_num))
  have hg' (r : ℝ) : deriv G r = deriv F r - r := by
    have hD : HasDerivAt (fun t : ℝ => t^2/2) r r := by
      have hp : HasDerivAt (fun t : ℝ => t*t) (r+r) r := by
        simpa only [id_eq, mul_one, one_mul] using (hasDerivAt_id r).fun_mul (hasDerivAt_id r)
      have hdp := hp.div_const 2
      rw [show (r+r)/2 = r by ring] at hdp
      simpa only [pow_two] using hdp
    exact (((hF.differentiable (by norm_num) r).hasDerivAt).sub hD).deriv
  have hg (T : ℝ) : ∀ r : ℝ, 0 < r → r ≤ T → deriv F r - r ≤ 0 := by
    apply scalar_nonpos_of_weighted_deriv (k := 1) one_pos (fun r => deriv F r - r) (hfc.sub continuous_id).continuousOn
    intro r hr _
    have eq := laplacian_radial_restriction f hf (1 : ℂ) (by simp) hrad r hr
    change Δ f (r • (1 : ℂ)) = deriv (deriv F) r +
      ((Module.finrank ℝ ℂ : ℝ)-1)/r*deriv F r at eq
    rw [Complex.finrank_real_complex] at eq
    norm_num at eq
    have hm := hΔ (r • (1 : ℂ))
    norm_num at hm
    rw [eq] at hm
    have hm' := mul_le_mul_of_nonneg_left hm hr.le
    have hr' : r * (r⁻¹ * deriv F r) = deriv F r := by field_simp
    have hh : deriv F r - r + r*(deriv (deriv F) r - 1) ≤ 0 := by
      rw [mul_add, hr'] at hm'
      linarith
    refine ⟨_, hh, ?_⟩
    have hF' : Differentiable ℝ (deriv F) := hF.differentiable_deriv_two
    simp only [Real.rpow_one]
    simpa only [id_eq, one_mul] using (hasDerivAt_id r).fun_mul (((hF' r).hasDerivAt).fun_sub (hasDerivAt_id r))
  intro r s hr hrs
  change G s ≤ G r
  apply (antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) s) hG.continuous.continuousOn
    (fun x _ => (hG x).differentiableWithinAt) ?_) ⟨hr,hrs⟩ ⟨hr.trans hrs,le_rfl⟩ hrs
  intro x hx
  rw [interior_Icc] at hx
  rw [hg']
  exact hg s x hx.1 hx.2.le

end VarianceRadialCalculus
#print axioms VarianceRadialCalculus.planar_radial_secants_of_laplacian

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem disk_radial_weighted_integral (f : ℝ → ℝ) :
    (∫ z : ℂ in ball 0 1, f ‖z‖) =
       2 * Real.pi * (∫ r : ℝ in (0:ℝ)..1, r * f r) := by
  rw [← integral_indicator isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let A : Set (ℝ × ℝ) := Iio (1 : ℝ) ×ˢ (Set.univ : Set ℝ)
  let B : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  change (∫ p : ℝ × ℝ in B,
      p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p)) = _
  have hEq : (∫ p : ℝ × ℝ in B,
      p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p)) =
      ∫ p : ℝ × ℝ in B, A.indicator (fun p => p.1 * f p.1) p := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hz : (Complex.polarCoord.symm p) ∈ ball (0 : ℂ) 1 ↔ p ∈ A := by
      simp [A, mem_ball, dist_zero_right, abs_of_pos hp1]
    change p.1 • (ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p) =
      A.indicator (fun p => p.1 * f p.1) p
    by_cases hpa : p ∈ A
    · rw [indicator_of_mem hpa, indicator_of_mem (hz.mpr hpa)]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul]
    · rw [indicator_of_notMem hpa, indicator_of_notMem (mt hz.mp hpa), smul_zero]
  rw [hEq, integral_indicator hA, Measure.restrict_restrict hA]
  have hab : A ∩ B = Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    simp [A, B, Set.prod_inter_prod, Iio_inter_Ioi]
  rw [hab, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : (∫ p : ℝ × ℝ, p.1 * f p.1
      ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi)))) =
      (∫ r : ℝ in Ioo 0 1, r * f r) * (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    simpa using (integral_prod_mul (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi)) (fun r => r * f r) (fun _ => (1 : ℝ)))
  rw [heq, setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  rw [show (∫ r : ℝ in Ioo 0 1, r * f r) = ∫ r : ℝ in (0 : ℝ)..1, r * f r by
    rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioo_eq_restrict_Ioc]]
  simp
  ring

end VarianceCut
#print axioms VarianceCut.disk_radial_weighted_integral

open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
namespace VarianceCut
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

theorem closedDisk_restrict_eq_open :
    (volume : Measure ℂ).restrict (closedBall 0 1) = volume.restrict (ball 0 1) := by
  have h := Measure.addHaar_sphere (volume : Measure ℂ) 0 1
  apply Measure.restrict_congr_set
  have hnot : ∀ᵐ x : ℂ ∂volume, x ∉ sphere 0 1 := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure ℂ) (sphere 0 1) = 0
    exact h
  filter_upwards [hnot] with x hx
  have hne : dist x 0 ≠ 1 := hx
  exact propext ⟨fun hl => lt_of_le_of_ne hl hne, le_of_lt⟩

theorem disk_weighted_normalized
    {c : ℝ≥0∞} (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (f : ℝ → ℝ) :
    (∫ z : ℂ, f ‖z‖ ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) =
       2 * (∫ r : ℝ in (0:ℝ)..1, r * f r) := by
  have hVolume : (volume : Measure ℂ).real (ball 0 1) = Real.pi := by
    have hh := disk_radial_weighted_integral (fun _ => 1)
    simp only [mul_one] at hh
    rw [show (∫ r : ℝ in (0:ℝ)..1, r) = 1/2 by
      simpa only [pow_one] using (show (∫ r : ℝ in (0:ℝ)..1, r^1) = 1/2 by rw [integral_pow]; norm_num)] at hh
    simp only [integral_const, smul_eq_mul, mul_one] at hh
    rw [measureReal_def, Measure.restrict_apply_univ] at hh
    rw [measureReal_def]
    linarith
  have hMass := hν.probability.measure_univ
  rw [Measure.restrict_smul, closedDisk_restrict_eq_open, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ] at hMass
  have hm' := congrArg ENNReal.toReal hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_one, ← measureReal_def, hVolume] at hm'
  rw [Measure.restrict_smul, closedDisk_restrict_eq_open, integral_smul_measure,
    disk_radial_weighted_integral]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_comm (2:ℝ) Real.pi, ← mul_assoc, hm', one_mul]

theorem planar_regularized_radial_laplacian_bound
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (ε : ℝ) (he : 0 < ε) (x : ℂ) :
      Δ (kernelAverage ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
       (radialPower ε (1/2))) x ≤ 2 := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  let ν := ω.restrict B
  let _ : IsProbabilityMeasure ν := hν.probability
  let k (r : ℝ) := (r^2+ε)^(-1/2:ℝ) + ε*(r^2+ε)^(-3/2:ℝ)
  let K (z : ℂ) := k ‖z‖
  have hKc : Continuous K := by
    change Continuous (radialPower (E := ℂ) ε (-1/2) + ε • radialPower ε (-3/2))
    exact (radialPower_smooth ε _ he).continuous.add ((radialPower_smooth ε _ he).continuous.const_smul ε)
  have hKm {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : k s ≤ k r := by
    have hq : r^2+ε ≤ s^2+ε := by nlinarith
    exact add_le_add (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num)) he.le)
  have hI (x : ℂ) : Integrable (fun y : ℂ => K (x-y)) ν :=
    (integrable_negative_radial_translate ε he (-1/2) (by norm_num) x).add
      ((integrable_negative_radial_translate ε he (-3/2) (by norm_num) x).const_mul ε)
  have hI₀ : Integrable K ν := by
    simpa only [K, zero_sub, norm_neg] using hI 0
  let g (y : ℂ) := x-y
  have hg : Measurable g := (continuous_const.sub continuous_id).measurable
  let γ := ν.map g
  let _ : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hpres : MeasurePreserving g (volume : Measure ℂ) volume := volume.measurePreserving_sub_left x
  have hcap : γ ≤ ω := by
    unfold γ ω
    calc
      ν.map g ≤ (c • (volume : Measure ℂ)).map g := Measure.map_mono hν.cap hg
      _ = _ := by rw [Measure.map_smul, hpres.map_eq]
  have hIγ : Integrable K γ :=
    (integrable_map_measure hKc.aestronglyMeasurable hg.aemeasurable).2 (hI x)
  have hcomp := capped_integral_ge_restrict_of_threshold B isClosed_closedBall.measurableSet hcap
    (-K) (-k 1) hIγ.neg hI₀.neg
    (fun z hz => neg_le_neg (hKm (norm_nonneg _) (by simpa [B, mem_closedBall, dist_zero_right] using hz)))
    (fun z hz => neg_le_neg (hKm zero_le_one (by
      by_contra! h
      exact hz (by simpa [B, mem_closedBall, dist_zero_right] using h.le))))
  change (∫ z : ℂ, -K z ∂ν) ≤ (∫ z : ℂ, -K z ∂γ) at hcomp
  rw [integral_neg, integral_neg, neg_le_neg_iff] at hcomp
  have hval : (∫ z, K z ∂ν) ≤ 2 := by
    change (∫ z : ℂ, k ‖z‖ ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) ≤ 2
    rw [disk_weighted_normalized hν k]
    let F (r : ℝ) := r^2 * (r^2+ε)^(-1/2:ℝ)
    have hder (r : ℝ) : HasDerivAt F (r * k r) r := by
      have ht : 0 < r^2+ε := by positivity
      have hh := (((hasDerivAt_id r).fun_pow 2).add_const ε).rpow_const (p := (-1/2:ℝ))
        (Or.inl ht.ne')
      have hh' := ((hasDerivAt_id r).fun_pow 2).fun_mul hh
      have hk := Real.rpow_add ht (-3/2:ℝ) 1
      rw [show (-3/2:ℝ)+1 = -1/2 by ring, Real.rpow_one] at hk
      norm_num at hk
      convert hh' using 1 <;> try rfl
      norm_num [k]
      rw [hk]
      ring
    have hI : IntervalIntegrable (fun r : ℝ => r*k r) volume 0 1 := by
      apply Continuous.intervalIntegrable
      have hC (q : ℝ) : Continuous (fun r : ℝ => (r^2+ε)^q) :=
        have hb : Continuous (fun r : ℝ => r^2+ε) := (continuous_pow 2).add continuous_const
        hb.rpow_const (fun r => Or.inl (show r^2+ε ≠ 0 by positivity))
      exact continuous_id.mul ((hC _).add (continuous_const.mul (hC _)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r) hI]
    simp [F]
    have h : (1+ε)^(-1/2:ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1 by norm_num)
        (show (1:ℝ)≤1+ε by linarith) (show (-1/2:ℝ)≤0 by norm_num)
    linarith
  change Δ (kernelAverage ν (radialPower ε (1/2))) x ≤ 2
  rw [(laplacian_radialPower_average ν ε (1/2) he le_rfl
    (regularized_norm_translate_integrable ν ε he hν.firstMoment)).2,
      laplacian_regularized_norm ε he]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat] 
  norm_num
  have hKeq : (radialPower (E := ℂ) ε (-(1/2)) + ε • radialPower ε (-(3/2))) = K := by
    funext z
    change (‖z‖^2+ε)^(-(1/2):ℝ) + ε*(‖z‖^2+ε)^(-(3/2):ℝ) = k ‖z‖
    unfold k
    rw [show (-(1/2):ℝ) = -1/2 by ring, show (-(3/2):ℝ) = -3/2 by ring]
  rw [hKeq]
  change (∫ y : ℂ, K (x-y) ∂ν) ≤ 2
  rw [← integral_map (μ := ν) hg.aemeasurable hKc.aestronglyMeasurable]
  exact hcomp.trans hval

end VarianceCut
#print axioms VarianceCut.planar_regularized_radial_laplacian_bound

open MeasureTheory Set Metric Filter
open scoped ENNReal Laplacian Topology
namespace VarianceCut
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage

theorem planar_disk_cap_invariant (c : ℝ≥0∞) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)).map L =
      (c • (volume : Measure ℂ)).restrict (closedBall 0 1) := by
  let B : Set ℂ := closedBall 0 1
  let ω := c • (volume : Measure ℂ)
  have hL := L.continuous.measurable
  have hInv : ω.map L = ω := by
    unfold ω
    rw [Measure.map_smul, L.measurePreserving.map_eq]
  change (ω.restrict B).map L = ω.restrict B
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply hL hU, Measure.restrict_apply (hL hU), Measure.restrict_apply hU]
  nth_rw 2 [← hInv]
  rw [Measure.map_apply hL (hU.inter isClosed_closedBall.measurableSet)]
  congr 1
  ext z
  simp [B, mem_closedBall, dist_zero_right]

theorem planar_disk_potential_minus_quadratic_antitone
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
    distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) (s • (1 : ℂ))
       - s^2/2 ≤
    distancePotential ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) (r • (1 : ℂ))
       - r^2/2 := by
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let _ : IsProbabilityMeasure ν := hν.probability
  let P := distancePotential ν
  have hPr : ∀ z : ℂ, P z = kernelAverage ν (fun w : ℂ => ‖w‖) z := fun _ => rfl
  change P (s • (1:ℂ)) - s^2/2 ≤ P (r • (1:ℂ)) - r^2/2
  by_contra! h
  let d : ℝ := (P (s • (1:ℂ)) - s^2/2) - (P (r • (1:ℂ)) - r^2/2)
  have hd : 0 < d := sub_pos.mpr h
  let ε := (d/2)^2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hsqrt : Real.sqrt ε = d/2 := Real.sqrt_sq (by positivity)
  let f := kernelAverage ν (radialPower ε (1/2))
  have hf : ContDiff ℝ 2 f := (laplacian_radialPower_average ν ε (1/2) he le_rfl
    (regularized_norm_translate_integrable ν ε he hν.firstMoment)).1
  have hfR : ∀ z : ℂ, f z = f (‖z‖ • (1:ℂ)) := by
    intro z
    apply kernelAverage_radial ν _ (radialPower_smooth ε _ he).continuous
    · intro a b hab
      simp [radialPower, hab]
    · exact planar_disk_cap_invariant c
    · simp
  have hΔ : ∀ z : ℂ, Δ f z ≤ 2 := planar_regularized_radial_laplacian_bound hν ε he
  have hG := planar_radial_secants_of_laplacian f hf hfR hΔ r s hr hrs
  have h₁ := (regularized_norm_kernel_average_bound ν ε he hν.firstMoment (s • (1:ℂ))).1
  have h₂ := (regularized_norm_kernel_average_bound ν ε he hν.firstMoment (r • (1:ℂ))).2
  rw [← hPr] at h₁ h₂
  simp only [probReal_univ, one_mul, hsqrt] at h₂
  change P (s • (1:ℂ)) ≤ f (s • (1:ℂ)) at h₁
  change f (r • (1:ℂ)) ≤ P (r • (1:ℂ)) + d/2 at h₂
  have h₂' : f (r • (1:ℂ)) ≤ P (r • (1:ℂ)) +
       ((P (s • (1:ℂ)) - s^2/2) - (P (r • (1:ℂ)) - r^2/2))/2 := h₂
  linarith only [hG, h₁, h₂', h]

end VarianceCut
#print axioms VarianceCut.planar_disk_potential_minus_quadratic_antitone

open MeasureTheory Set Metric
open scoped ENNReal
namespace VarianceCut

theorem planar_disk_second_reference
    {c : ℝ≥0∞}
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) :
    (∫ z : ℂ, ‖z‖^2 ∂((c • (volume : Measure ℂ)).restrict (closedBall 0 1))) = 1/2 := by
  rw [disk_weighted_normalized hν (fun r : ℝ => r^2)]
  have hh : (∫ r : ℝ in (0 : ℝ)..1, r * r^2) = 1/4 := by
    simp only [← pow_succ']
    rw [integral_pow]
    norm_num
  rw [hh]
  norm_num

theorem planar_disk_strict_optimality_of_mean_lower
    {c : ℝ≥0∞} {α : Measure ℂ}
    (hα : CenteredCappedLaw c α)
    (hν : CenteredCappedLaw c ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hmeanlo : 17/20 ≤ innerSpaceMean ((c • (volume : Measure ℂ)).restrict (closedBall 0 1))
      ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)))
    (hne : α ≠ (c • (volume : Measure ℂ)).restrict (closedBall 0 1)) :
    pairDistanceVariance ((c • (volume : Measure ℂ)).restrict (closedBall 0 1)) <
      pairDistanceVariance α := by
  let ν : Measure ℂ := (c • (volume : Measure ℂ)).restrict (closedBall 0 1)
  let _ : IsProbabilityMeasure ν := hν.probability
  let P := distancePotential ν
  have hs := planar_disk_second_reference hν
  have h2 : MemLp (fun z : ℂ => ‖z‖) 2 ν := by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
    simpa [ν, Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast] using hν.h₂
  have hG := DistanceVarianceGini.gini_complex_centered ν h2 hν.centered
  rw [centered_pair_square ν hν.firstMoment hν.h₂ hν.centered, hs] at hG
  have hmhi : innerSpaceMean ν ν ≤ 91/100 := by
    have hpi : Real.pi^2/12 < (91/100)^2 := by
      nlinarith [Real.pi_pos, Real.pi_lt_d4]
    have hG' : (innerSpaceMean ν ν)^2 ≤ Real.pi^2/12 := by simpa [innerSpaceMean] using hG
    by_contra! hh
    nlinarith
  have hrad (z : ℂ) : P z = P (‖z‖ • (1:ℂ)) :=
    potential_eq_of_norm_eq ν (planar_disk_cap_invariant c) (by simp)
  refine planar_ball_strict_of_secants_and_reference_moments hα hν (1 - 2 * P 1)
    (fun z hz => ?_) (fun z hz => ?_) hs hmeanlo hmhi hne
  · have h := planar_disk_potential_minus_quadratic_antitone hν ‖z‖ 1 (norm_nonneg z) hz
    change P ((1:ℝ) • (1:ℂ)) - 1^2/2 ≤ P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 at h
    rw [one_smul, ← hrad] at h
    change ‖z‖^2 - 2 * P z ≤ 1 - 2 * P 1
    linarith
  · have h := planar_disk_potential_minus_quadratic_antitone hν 1 ‖z‖ zero_le_one hz.le
    change P (‖z‖ • (1:ℂ)) - ‖z‖^2/2 ≤ P ((1:ℝ) • (1:ℂ)) - 1^2/2 at h
    rw [one_smul, ← hrad] at h
    change 1 - 2 * P 1 ≤ ‖z‖^2 - 2 * P z
    linarith

end VarianceCut
#print axioms VarianceCut.planar_disk_strict_optimality_of_mean_lower


end NativeLow
