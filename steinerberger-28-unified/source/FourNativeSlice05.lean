import FourNativeSlice04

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




namespace VarianceDFour

noncomputable def piL : ℝ := 314159/100000
noncomputable def piU : ℝ := 314160/100000
noncomputable def meanL : ℝ := 16384/(4725*piU)
noncomputable def meanU : ℝ := 16384/(4725*piL)
noncomputable def slopeL : ℝ := (9/4)*meanL-8/5
noncomputable def slopeU : ℝ := (9/4)*meanU-8/5
noncomputable def beta : ℝ := 879/1000
noncomputable def sphereCL : ℝ := 225*piL^2/2048-1

theorem rational_certificate :
    0 < meanL ∧ 0 < slopeL ∧ 0 < beta ∧ 0 < sphereCL ∧
    0 < 2/slopeU-2*meanU ∧
    638/10000 < (2/slopeU-2*meanU)/slopeU ∧
    1073/10000 < slopeL-(45/64)*meanU ∧
    slopeU-46/10000 < beta ∧
    0 < 2/beta-meanU ∧
    1157/10000 < sphereCL*(2/beta-meanU)^2 ∧
    4/3-meanL^2 < 1151/10000 := by
  norm_num [piL, piU, meanL, meanU, slopeL, slopeU, beta, sphereCL]

theorem high_mean_excludes_optimum {m M v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU)
    (hM : 2/beta-m < M)
    (hVar : sphereCL*M^2 ≤ v) :
    4/3-m^2 < v := by
  obtain ⟨hm0,_,_,hC,_,_,_,_,hT,hSphere,hBall⟩ := rational_certificate
  have hMM : 2/beta-meanU < M := by linarith
  have hsM := pow_lt_pow_left₀ hMM hT.le (by decide : (2:ℕ) ≠ 0)
  have hsm := pow_le_pow_left₀ hm0.le hml 2
  have hSC := mul_lt_mul_of_pos_left hsM hC
  linarith

theorem outside_removed_mass_gap {δ : ℝ} (hδ : 638/10000 < δ) :
    (46/10000)*δ < (65/10000)*(δ-169/10000) := by
  linarith

end VarianceDFour
#print axioms VarianceDFour.rational_certificate
#print axioms VarianceDFour.high_mean_excludes_optimum


open MeasureTheory Set
namespace VarianceDFour
open VarianceCut VarianceKernelAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A rotationally invariant unit-sphere probability law dominates the mean
distance of all probability laws with the same second moment about the origin.
No formula for that spherical law's mean is assumed. -/
theorem spherical_mean_dominates_unit_second_moment
    (hd : 4 ≤ Module.finrank ℝ E) (μ σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hμ₁ : Integrable (fun x : E => ‖x‖) μ)
    (hμ₂ : Integrable (fun x : E => ‖x‖^2) μ)
    (hμq : (∫ x : E, ‖x‖^2 ∂μ) = 1)
    (hσ : ∀ L : E ≃ₗᵢ[ℝ] E, σ.map L = σ)
    (hsph : ∀ᵐ x ∂σ, ‖x‖ = 1) :
    innerSpaceMean μ μ ≤ innerSpaceMean σ σ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R:=ℝ)
    (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  have hσ₁ : Integrable (fun x : E => ‖x‖) σ :=
    (integrable_const (1:ℝ)).congr (hsph.mono fun _ hx => hx.symm)
  let ψ (s : ℝ) := distancePotential σ (Real.sqrt s • e)
  have hψ : Continuous ψ := (potential_lipschitz σ hσ₁).continuous.comp (by fun_prop)
  have hψc : ConcaveOn ℝ (Ici 0) ψ :=
    (VarianceRegularizedAverage.strictConcaveOn_kernelAverage_norm_squared_radius
      (μ := σ) hσ₁ hd hσ e he).concaveOn
  have hp : ∀ x : E, ψ (‖x‖^2) = distancePotential σ x := by
    intro x
    apply potential_eq_of_norm_eq σ hσ
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hpi : Integrable (ψ ∘ fun x : E => ‖x‖^2) μ :=
    (integrable_distancePotential μ σ hμ₁ hσ₁).congr
      (Filter.Eventually.of_forall (fun x => (hp x).symm))
  have hJ := hψc.le_map_integral hψ.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun x : E => show ‖x‖^2 ∈ Ici (0:ℝ) from sq_nonneg ‖x‖))
    hμ₂ hpi
  simp_rw [hp] at hJ
  rw [hμq] at hJ
  have hσc : (∫ x, distancePotential σ x ∂σ) = ψ 1 := by
    calc
      _ = ∫ _ : E, ψ 1 ∂σ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hsph] with x hx
        rw [← hp x, hx, one_pow]
      _ = _ := by simp
  have hh := distance_mean_deficit μ σ hμ₁ hσ₁
  linarith

end VarianceDFour
#print axioms VarianceDFour.spherical_mean_dominates_unit_second_moment


open MeasureTheory Set Filter
open scoped Laplacian Topology ENNReal
namespace VarianceDFour
open VarianceRadialCalculus VarianceKernelAverage VarianceRegularizedAverage VarianceLocalConcavity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A uniform small-regularization bilaplacian estimate on the unit ball
gives a precise squared-radius concavity correction in dimension four. -/
theorem quantitative_potential_concavity_of_bilaplacian
    (hd : Module.finrank ℝ E = 4) (μ : Measure E) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : E => ‖x‖) μ)
    (hμ : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ)
    (e : E) (he : ‖e‖ = 1) (K : ℝ)
    (hΔ : ∀ᶠ n : ℕ in atTop, ∀ x : E, ‖x‖ ≤ 1 →
      (Δ (Δ (kernelAverage μ (radialPower (1/((n:ℝ)+1)) (1/2))))) x ≤ -K) :
    ConcaveOn ℝ (Icc 0 1)
      (fun s => kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
        + (K/192)*s^2) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let P (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let F (n : ℕ) (s : ℝ) := kernelAverage μ (radialPower (ε n) (1/2)) (Real.sqrt s • e)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hlim (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (P s)) := by
    have h0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs0 : Tendsto (fun n => Real.sqrt (ε n)) atTop (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ ε) atTop (𝓝 0)
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp h0)
    have hu := (tendsto_const_nhds (x := P s)).add hs0
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      exact (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm _).1
    · intro n
      unfold F P
      simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using
        (regularized_norm_kernel_average_bound μ (ε n) (hε n) hm (Real.sqrt s • e)).2
  have hconc : ∀ᶠ n in atTop, ConcaveOn ℝ (Icc 0 1)
      (fun s => F n s + (K/192)*s^2) := by
    filter_upwards [hΔ] with n hn
    let U := kernelAverage μ (radialPower (ε n) (1/2))
    let V := Δ U
    have hU : ContDiff ℝ 2 U :=
      (laplacian_radialPower_average μ (ε n) (1/2) (hε n) le_rfl
        (regularized_norm_translate_integrable μ _ (hε n) hm)).1
    have hV' : V = kernelAverage μ
      ((3:ℝ) • radialPower (ε n) (-1/2) + ε n • radialPower (ε n) (-3/2)) := by
      unfold V U
      rw [(laplacian_radialPower_average μ (ε n) (1/2) (hε n) le_rfl
        (regularized_norm_translate_integrable μ _ (hε n) hm)).2,
        laplacian_regularized_norm _ (hε n), hd]
      norm_num
    have hV : ContDiff ℝ 2 V := by
      rw [hV']
      exact (smul_pair_laplacian_average μ (ε n) (-1/2) (-3/2) 3 (ε n)
        (hε n) (by norm_num) (by norm_num)).1
    have hnorm (x : E) : ‖x‖ = ‖‖x‖ • e‖ := by simp [norm_smul, he]
    have hUr (x : E) : U x = U (‖x‖ • e) := by
      apply kernelAverage_radial μ _ (radialPower_smooth _ _ (hε n)).continuous
        (by intro x y h; simp only [radialPower,h]) hμ (hnorm x)
    have hVr (x : E) : V x = V (‖x‖ • e) := by
      rw [hV']
      apply kernelAverage_radial μ _ _
        (by intro x y h; simp only [Pi.add_apply, Pi.smul_apply,radialPower,h]) hμ (hnorm x)
      exact (((radialPower_smooth _ _ (hε n)).const_smul (3:ℝ)).add
        ((radialPower_smooth _ _ (hε n)).const_smul (ε n))).continuous
    let f (r : ℝ) := U (r • e)
    let g (r : ℝ) := V (r • e)
    apply concave_with_quadratic_correction (d := 4) (by norm_num) f g
      (hU.comp (contDiff_id.smul contDiff_const)) (hV.comp (contDiff_id.smul contDiff_const))
    · intro r hr _
      have h := laplacian_radial_restriction U hU e he hUr r hr
      rw [hd] at h
      simpa only [Nat.cast_ofNat] using h
    · intro r hr hrT
      have h := laplacian_radial_restriction V hV e he hVr r hr
      rw [hd] at h
      simp only [Nat.cast_ofNat] at h
      change (Δ V) (r • e) = _ at h
      rw [← h]
      have hnormr : ‖r • e‖ ≤ 1 := by
        simpa [norm_smul, he, abs_of_pos hr] using hrT.le
      change (Δ (Δ U)) (r • e) ≤ -8*(4:ℝ)*(4+2)*(K/192)
      have hb : -8*(4:ℝ)*(4+2)*(K/192) = -K := by ring
      rw [hb]
      exact hn _ hnormr
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hh (w : ℝ) : Tendsto (fun n => F n w + (K/192)*w^2) atTop
      (𝓝 (P w + (K/192)*w^2)) := (hlim w).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (((hh x).const_smul a).add ((hh y).const_smul b))
    (hh z) (hconc.mono fun n hn => hn.2 hx hy ha hb hab)

end VarianceDFour
#print axioms VarianceDFour.quantitative_potential_concavity_of_bilaplacian


namespace VarianceDFour
open Set

theorem inward_corrected_secant {P : ℝ → ℝ} {c s : ℝ}
    (hCorr : ConcaveOn ℝ (Icc 0 1) (fun t => P t + c*t^2))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    P 1 - P s ≤ (1-s)*(P 1-P 0-c*s) := by
  have h := hCorr.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr hs1) hs0
    (sub_add_cancel (1:ℝ) s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow, add_zero] at h
  nlinarith

theorem outward_corrected_secant {P : ℝ → ℝ} {c t : ℝ}
    (hP : ConcaveOn ℝ (Ici 0) P)
    (hCorr : ConcaveOn ℝ (Icc 0 1) (fun r => P r + c*r^2))
    (ht : 1 ≤ t) :
    P t - P 1 ≤ (t-1)*(P 1-P 0-c/2) := by
  have hpos : 0 < t-1/2 := by linarith
  let a := (t-1)/(t-1/2)
  let b := (1/2)/(t-1/2)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) hpos.le
  have hb : 0 ≤ b := div_nonneg (by norm_num) hpos.le
  have hne : t-1/2 ≠ 0 := hpos.ne'
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div]
    apply (div_eq_iff hne).2
    ring
  have hp := hP.2 (show (1/2:ℝ) ∈ Ici 0 by norm_num)
    (show t ∈ Ici 0 by exact zero_le_one.trans ht) ha hb hab
  have harg : a*(1/2)+b*t=1 := by
    unfold a b
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff hne).2
    ring
  simp only [smul_eq_mul, harg] at hp
  have hp' := mul_le_mul_of_nonneg_right hp hpos.le
  have hp'' : (t-1)*P (1/2)+(1/2)*P t ≤ (t-1/2)*P 1 := by
    have eqa : (a*P (1/2))*(t-1/2) = (t-1)*P (1/2) := by
      unfold a
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hne]
    have eqb : (b*P t)*(t-1/2) = (1/2)*P t := by unfold b; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hne]
    rw [add_mul,eqa,eqb] at hp'
    linarith
  have hmid := inward_corrected_secant hCorr (s:=1/2) (by norm_num) (by norm_num)
  have hmid' := mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr ht)
  nlinarith

end VarianceDFour
#print axioms VarianceDFour.outward_corrected_secant

namespace VarianceDFour

theorem comparison_excludes_strictly_larger_second_moment {m M A δ v : ℝ}
    (hml : meanL ≤ m) (hmu : m ≤ meanU) (hAl : slopeL ≤ A) (hAu : A ≤ slopeU)
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hEq : v = 4/3-m^2 + (2*δ-(M-m)*(M+m)))
    (hSphere : sphereCL*M^2 ≤ v)
    (hBase : M-m < A*δ)
    (hRefined : 638/10000 < δ → M-m < beta*δ) :
    4/3-m^2 < v := by
  obtain ⟨hm0,hAl0,hb0,_,hPos,hδ0,_,_,_,_,_⟩ := rational_certificate
  have ha : 0 < A := hAl0.trans_le hAl
  have hAu0 := ha.trans_le hAu
  have hsum : 0 < M+m := add_pos_of_nonneg_of_pos hM (hm0.trans_le hml)
  by_cases hM0 : M+m ≤ 2/A
  · have h1 := mul_lt_mul_of_pos_right hBase hsum
    have h2 := mul_le_mul_of_nonneg_left hM0 (mul_pos ha hδ).le
    have h3 : (A*δ)*(2/A) = 2*δ := by field_simp [ha.ne']
    linarith [h1.trans_le (h2.trans_eq h3)]
  · have hgap : 2/slopeU-2*meanU < M-m := by
      have hrecip := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ha hAu
      linarith [lt_of_not_ge hM0]
    have hδlarge : 638/10000 < δ := by
      have hAU := mul_le_mul_of_nonneg_right hAu hδ.le
      have hlt := hgap.trans (hBase.trans_le hAU)
      have hdiv := (div_lt_iff₀ hAu0).2 (by simpa only [mul_comm slopeU δ] using hlt)
      exact hδ0.trans hdiv
    by_cases hM1 : M+m ≤ 2/beta
    · have h1 := mul_lt_mul_of_pos_right (hRefined hδlarge) hsum
      have h2 := mul_le_mul_of_nonneg_left hM1 (mul_pos hb0 hδ).le
      have h3 : (beta*δ)*(2/beta) = 2*δ := by field_simp [hb0.ne']
      linarith [h1.trans_le (h2.trans_eq h3)]
    · exact high_mean_excludes_optimum hml hmu (by linarith [lt_of_not_ge hM1]) hSphere

end VarianceDFour
#print axioms VarianceDFour.comparison_excludes_strictly_larger_second_moment

end NativeLow
