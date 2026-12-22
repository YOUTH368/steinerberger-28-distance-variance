import ActualStrongRadiusComparison
import ConvexGeometryCore
import RadialLawFubini
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def SameMomentVarianceComparison (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (α β η : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure η] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hα : Integrable (fun z : E => ‖z‖) α)
    (_hβ : Integrable (fun z : E => ‖z‖) β)
    (_hα₂ : Integrable (fun z : E => ‖z‖^2) α)
    (_hβ₂ : Integrable (fun z : E => ‖z‖^2) β)
    (_hαc : (∫ z : E, z ∂α) = 0)
    (_hβc : (∫ z : E, z ∂β) = 0)
    (_hd : 4 ≤ Module.finrank ℝ E)
    (_hrot : ∀ L : E ≃ₗᵢ[ℝ] E, β.map L = β)
    (_hs0 : ∀ᵐ s ∂ν, 0 ≤ s) (_hsI : Integrable (fun s : ℝ => s) ν)
    (_hmpos : 0 < ∫ s, s ∂ν)
    (e : E) (_he : ‖e‖ = 1) (_hLaw : RadiusLawFubini.RadiusLaw α η ν)
    (_hmap : β = η.map (fun x : E => Real.sqrt (∫ s, s ∂ν) • x)),
    (∫ s,s ∂ν)*pairDistanceVariance η ≤ pairDistanceVariance α

/-- Preserve the second-moment factor in the centered star-body comparison. -/
theorem centered_starBody_variance_secondMoment_comparison
    (K : Set E) (hK : IsClosed K) (h0 : 0 ∈ K) (hstar : StarConvex ℝ 0 K)
    (hsub : K ⊆ closedBall (0 : E) 1) (hd : 4 ≤ Module.finrank ℝ E)
    (hvol : (volume : Measure E) K ≠ 0) (hAnalytic : SameMomentVarianceComparison E)
    (hcenter : (∫ x : E, x ∂(((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K)) = 0) :
    let v := (unitBallProb : Measure E) K
    let r := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
    let α := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
    let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
      (volume : Measure E).restrict (closedBall (0 : E) r)
    (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
      pairDistanceVariance γ * (∫ x : E, ‖x‖^2 ∂α) ≤
        pairDistanceVariance α * (∫ x : E, ‖x‖^2 ∂γ) := by
  dsimp only
  let η := (unitBallProb : Measure E)
  let v := η K
  let d := (Module.finrank ℝ E : ℝ)
  let k := v.toReal ^ (2 / d)
  let r := v.toReal ^ (1 / d)
  let α := v⁻¹ • η.restrict K
  let α' := ((volume : Measure E) K)⁻¹ • (volume : Measure E).restrict K
  let γ := ((volume : Measure E) (closedBall (0 : E) r))⁻¹ •
    (volume : Measure E).restrict (closedBall (0 : E) r)
  change (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K ∧
    pairDistanceVariance γ * (∫ x : E, ‖x‖^2 ∂α') ≤
      pairDistanceVariance α' * (∫ x : E, ‖x‖^2 ∂γ)
  have hdN : 0 < Module.finrank ℝ E := by omega
  have hdR : 0 < d := by
    change 0 < (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdN
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdN
  obtain ⟨hv0, hnorm⟩ := unitBallProb_restrict_normalize K hK.measurableSet hsub hvol
  have hαeq : α = α' := hnorm
  have hαc : (∫ x : E, x ∂α) = 0 := by rw [hαeq]; exact hcenter
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η K)
  have hk : 0 < k := Real.rpow_pos_of_pos hv _
  obtain ⟨ν,hν,hα,hlaw,hs,hsI,hmpos,_,_,_⟩ :=
    starBody_exists_squared_scale K hK h0 hstar hsub hdN hv0
  let _ : IsProbabilityMeasure α := hα
  let _ : IsProbabilityMeasure ν := hν
  obtain ⟨hα1,hα2⟩ := finite_moments_of_unitBall_restriction η α K hK.measurableSet hsub v⁻¹ rfl
  let t := Real.sqrt (∫ s,s ∂ν)
  let β := η.map (fun x : E => t • x)
  obtain ⟨hβ,hβ1,hβ2,hβc,hβrot⟩ := unitBallProb_dilation_data (E := E) t (Real.sqrt_pos.mpr hmpos)
  let _ : IsProbabilityMeasure β := hβ
  obtain ⟨e,he⟩ := exists_norm_eq (E := E) (show 0 ≤ (1 : ℝ) from zero_le_one)
  have hmiddle : (∫ s, s ∂ν) * pairDistanceVariance η ≤ pairDistanceVariance α :=
    hAnalytic α β η ν hα1 hβ1 hα2 hβ2 hαc hβc
      hd hβrot (hs.mono fun _ hs' => hs'.1.le) hsI hmpos e he hlaw rfl
  have hr : Real.sqrt k = r := by
    dsimp only [k,r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le]
    congr 1
    field_simp [hdR.ne']
  have hrpos : 0 < r := hr ▸ Real.sqrt_pos.mpr hk
  have hVolEq : (volume : Measure E) (closedBall (0 : E) r) = (volume : Measure E) K := by
    have hscale := (relative_volume_matching_scale (Module.finrank ℝ E) hdN v.toReal hv).2.2
    change (Real.sqrt k) ^ Module.finrank ℝ E = v.toReal at hscale
    rw [hr] at hscale
    have hvolunit : (volume : Measure E) (closedBall (0 : E) 1) ≠ 0 :=
      (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
    have hrel : η K =
        (volume : Measure E) K / (volume : Measure E) (closedBall (0 : E) 1) :=
      unitBallProb_apply_eq_relative_volume K hK.measurableSet hsub
    rw [Measure.addHaar_closedBall' (volume : Measure E) (0 : E) hrpos.le,
      hscale, ENNReal.ofReal_toReal (measure_ne_top η K), hrel, div_eq_mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel hvolunit measure_closedBall_lt_top.ne, mul_one]
  have hγ : η.map (fun x : E => Real.sqrt k • x) = γ := by
    rw [hr]
    exact map_smul_unitBallProb r hrpos
  let m := ∫ s : ℝ, s ∂ν
  let Q := ∫ x : E, ‖x‖^2 ∂η
  have hQ0 : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have hαQ : (∫ x : E, ‖x‖^2 ∂α') = m*Q := by
    rw [← hαeq]
    exact RadiusLawFubini.radial_law_second_moment α η ν (hs.mono fun _ hs' => hs'.1.le) hlaw
  have hγQ : (∫ x : E, ‖x‖^2 ∂γ) = k*Q := by
    rw [← hγ,integral_map (by fun_prop : Measurable (fun x : E => Real.sqrt k • x)).aemeasurable (by fun_prop)]
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hk.le]
    rw [integral_const_mul]
  have hγV : pairDistanceVariance γ = k*pairDistanceVariance η := by
    rw [← hγ]
    simpa only [zero_add, Real.sq_sqrt hk.le] using
      pairDistanceVariance_map_affinity η (0 : E) (Real.sqrt k) (Real.sqrt_pos.2 hk)
  rw [hαeq] at hmiddle
  refine ⟨hVolEq,?_⟩
  rw [hαQ,hγQ,hγV]
  calc
    _ = (m*pairDistanceVariance η)*(k*Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmiddle (mul_nonneg hk.le hQ0)


#print axioms centered_starBody_variance_secondMoment_comparison
end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- Taking moments about the translated center removes the translation. -/
theorem centered_secondMoment_map_affinity (μ : Measure E) (a : E) (r : ℝ) (hr : 0 < r) :
    (∫ z : E, ‖z - a‖ ^ 2 ∂μ.map (fun x : E => a + r • x)) =
      r ^ 2 * (∫ x : E, ‖x‖ ^ 2 ∂μ) := by
  have hf : Measurable (fun x : E => a + r • x) := by fun_prop
  have hg : Continuous (fun z : E => ‖z - a‖ ^ 2) := by fun_prop
  rw [integral_map hf.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable]
  simp_rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
    MeasureTheory.integral_const_mul]

/-- The stronger, cross-multiplied comparison in original coordinates. -/
theorem closedConvex_variance_secondMoment_ge_centroid_ball
    (K : Set E) (hK : IsClosed K) (hConv : Convex ℝ K)
    (hb : Bornology.IsBounded K) (hvol : (volume : Measure E) K ≠ 0)
    (hd : 4 ≤ Module.finrank ℝ E) (hAnalytic : SameMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a t)) *
          (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume K) ≤
        pairDistanceVariance (normalizedVolume K) *
          (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume (closedBall a t)) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨R,hR,hCL,hcv,h0,hsub,hLvol,hc,hmap⟩ :=
    closedConvex_normalization_data K hK hConv hb hvol
  let f : E → E := fun x => a + R • x
  let L := f ⁻¹' K
  let η := (unitBallProb : Measure E)
  let v := η L
  let t := v.toReal ^ (1 / (Module.finrank ℝ E : ℝ))
  have hv0 : v ≠ 0 := (unitBallProb_restrict_normalize L hCL.measurableSet hsub hLvol).1
  have hv : 0 < v.toReal := ENNReal.toReal_pos hv0 (measure_ne_top η L)
  have ht : 0 < t := Real.rpow_pos_of_pos hv _
  have hLt : (volume : Measure E) L ≠ ∞ :=
    ((isBounded_closedBall.subset hsub).measure_lt_top).ne
  obtain ⟨hVnorm,hcmp⟩ := centered_starBody_variance_secondMoment_comparison L hCL h0
    (hcv.starConvex h0) hsub hd hLvol hAnalytic hc
  let B := closedBall a (R * t)
  let B₀ := closedBall (0 : E) t
  change (volume : Measure E) B₀ = (volume : Measure E) L at hVnorm
  change pairDistanceVariance (normalizedVolume B₀) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume L) ≤
    pairDistanceVariance (normalizedVolume L) *
      (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume B₀) at hcmp
  change (normalizedVolume L).map f = normalizedVolume K at hmap
  have hpre : f ⁻¹' B = B₀ := affinity_preimage_closedBall a R t hR
  have hBmap : (normalizedVolume B₀).map f = normalizedVolume B := by
    rw [← hpre]
    exact normalizedVolume_map_affinity B isClosed_closedBall.measurableSet a R hR
  have V1 := volume_affinity_preimage B isClosed_closedBall.measurableSet a R hR
  have V2 := volume_affinity_preimage K hK.measurableSet a R hR
  change (volume : Measure E) (f ⁻¹' B) = _ at V1
  change (volume : Measure E) L = _ at V2
  rw [hpre, hVnorm, V2] at V1
  let w := ENNReal.ofReal ((R ^ Module.finrank ℝ E)⁻¹)
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _))).ne'
  have hwt : w ≠ ∞ := ENNReal.ofReal_ne_top
  have hVeq : (volume : Measure E) B = (volume : Measure E) K :=
    (ENNReal.mul_right_inj hw0 hwt).1 V1.symm
  let _ : IsProbabilityMeasure (normalizedVolume L) := normalizedVolume_probability L hLvol hLt
  let _ : IsProbabilityMeasure (normalizedVolume B₀) := normalizedVolume_probability B₀
    (measure_closedBall_pos volume (0 : E) ht).ne' measure_closedBall_lt_top.ne
  refine ⟨R*t, mul_pos hR ht, hVeq, ?_⟩
  change pairDistanceVariance (normalizedVolume B) *
      (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume K) ≤
    pairDistanceVariance (normalizedVolume K) *
      (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume B)
  have hVB : pairDistanceVariance (normalizedVolume B) =
      R ^ 2 * pairDistanceVariance (normalizedVolume B₀) := by
    rw [← hBmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume B₀) a R hR
  have hVK : pairDistanceVariance (normalizedVolume K) =
      R ^ 2 * pairDistanceVariance (normalizedVolume L) := by
    rw [← hmap]
    exact pairDistanceVariance_map_affinity (normalizedVolume L) a R hR
  have hMB : (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume B) =
      R ^ 2 * (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume B₀) := by
    rw [← hBmap]
    exact centered_secondMoment_map_affinity (normalizedVolume B₀) a R hR
  have hMK : (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume K) =
      R ^ 2 * (∫ x : E, ‖x‖ ^ 2 ∂normalizedVolume L) := by
    rw [← hmap]
    exact centered_secondMoment_map_affinity (normalizedVolume L) a R hR
  rw [hVB,hVK,hMB,hMK]
  nlinarith only [mul_le_mul_of_nonneg_left hcmp (sq_nonneg (R ^ 2))]

/-- The strong comparison for all convex finite-positive-volume competitors,
including non-closed and non-Borel sets. All quantities use normalized actual
Haar volume; the second moments are taken about the original centroid. -/
theorem convex_finiteVolume_variance_secondMoment_ge_centroid_ball_of_sameMoment
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 4 ≤ Module.finrank ℝ E)
    (hAnalytic : SameMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ t : ℝ, 0 < t ∧
      (volume : Measure E) (closedBall a t) = (volume : Measure E) K ∧
      pairDistanceVariance (normalizedVolume (closedBall a t)) *
          (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume K) ≤
        pairDistanceVariance (normalizedVolume K) *
          (∫ x : E, ‖x - a‖ ^ 2 ∂normalizedVolume (closedBall a t)) := by
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  have hBc : Bornology.IsBounded (closure K) :=
    convex_isBounded_of_positive_finite_volume (closure K) isClosed_closure.measurableSet
      hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin)
  obtain ⟨t,ht,hvolB,hcmp⟩ := closedConvex_variance_secondMoment_ge_centroid_ball (closure K)
    isClosed_closure hConv.closure hBc (hV.trans_ne hvol) hd hAnalytic
  rw [hmap,hV] at hvolB
  rw [hmap] at hcmp
  exact ⟨t,ht,hvolB,hcmp⟩

#print axioms centered_secondMoment_map_affinity
#print axioms closedConvex_variance_secondMoment_ge_centroid_ball
#print axioms convex_finiteVolume_variance_secondMoment_ge_centroid_ball_of_sameMoment

end ConvexDistancePolar



/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equal finite mass plus a threshold separating the two unmatched sets is
enough to compare their set integrals. No probability or geometry is assumed. -/
theorem setIntegral_le_of_equal_measure_exchange
    (μ : Measure Ω) (s t : Set Ω) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hvol : μ s = μ t) (hfin : μ s ≠ ∞) (f : Ω → ℝ) (c : ℝ)
    (hfs : IntegrableOn f s μ) (hft : IntegrableOn f t μ)
    (hlo : ∀ x ∈ s \ t, f x ≤ c) (hhi : ∀ x ∈ t \ s, c ≤ f x) :
    (∫ x in s, f x ∂μ) ≤ ∫ x in t, f x ∂μ := by
  have hvolDiff : μ (s \ t) = μ (t \ s) := measure_sdiff_symm
    hs.nullMeasurableSet ht.nullMeasurableSet hvol
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  let _ : IsFiniteMeasure (μ.restrict (s \ t)) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset))
  let _ : IsFiniteMeasure (μ.restrict (t \ s)) :=
    isFiniteMeasure_restrict.mpr (hvolDiff.symm.trans_ne
      (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)))
  have h1 : (∫ x in s \ t, f x ∂μ) ≤ ∫ _ : Ω in s \ t, c ∂μ := by
    apply integral_mono_ae (hfs.mono_set sdiff_subset) (integrable_const c)
    filter_upwards [ae_restrict_mem (hs.diff ht)] with x hx
    exact hlo x hx
  have h2 : (∫ _ : Ω in t \ s, c ∂μ) ≤ ∫ x in t \ s, f x ∂μ := by
    apply integral_mono_ae (integrable_const c) (hft.mono_set sdiff_subset)
    filter_upwards [ae_restrict_mem (ht.diff hs)] with x hx
    exact hhi x hx
  have hc : (∫ _ : Ω in s \ t, c ∂μ) = ∫ _ : Ω in t \ s, c ∂μ := by
    simp only [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ, hvolDiff]
  have hS := integral_inter_add_sdiff ht hfs
  have hT := integral_inter_add_sdiff hs hft
  rw [inter_comm t s] at hT
  rw [← hS, ← hT]
  exact add_le_add_right (h1.trans (hc.le.trans h2)) _

/-- Two-sided mass exchange reduces the difference of integrals on two sets
to explicit upper and lower comparisons on their added and removed parts. -/
theorem setIntegral_sub_ge_of_two_shell_comparison
    (μ : Measure Ω) (K B I O : Set Ω) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hI : MeasurableSet I) (hO : MeasurableSet O) (hKfin : μ K ≠ ∞) (hBfin : μ B ≠ ∞)
    (hIvol : μ (B \ K) = μ I) (hOvol : μ O = μ (K \ B))
    (f : Ω → ℝ) (cI cO : ℝ)
    (hfK : IntegrableOn f K μ) (hfB : IntegrableOn f B μ)
    (hfI : IntegrableOn f I μ) (hfO : IntegrableOn f O μ)
    (hIlo : ∀ x ∈ (B \ K) \ I, f x ≤ cI)
    (hIhi : ∀ x ∈ I \ (B \ K), cI ≤ f x)
    (hOlo : ∀ x ∈ O \ (K \ B), f x ≤ cO)
    (hOhi : ∀ x ∈ (K \ B) \ O, cO ≤ f x) :
    (∫ x in O, f x ∂μ) - (∫ x in I, f x ∂μ) ≤
      (∫ x in K, f x ∂μ) - (∫ x in B, f x ∂μ) := by
  have hRem := setIntegral_le_of_equal_measure_exchange μ (B \ K) I (hB.diff hK) hI hIvol
    (ne_top_of_le_ne_top hBfin (measure_mono sdiff_subset)) f cI
    (hfB.mono_set sdiff_subset) hfI hIlo hIhi
  have hAdd := setIntegral_le_of_equal_measure_exchange μ O (K \ B) hO (hK.diff hB) hOvol
    (hOvol.trans_ne (ne_top_of_le_ne_top hKfin (measure_mono sdiff_subset))) f cO
    hfO (hfK.mono_set sdiff_subset) hOlo hOhi
  have hKsplit := integral_inter_add_sdiff hB hfK
  have hBsplit := integral_inter_add_sdiff hK hfB
  rw [inter_comm B K] at hBsplit
  linarith only [hRem,hAdd,hKsplit,hBsplit]

#print axioms setIntegral_le_of_equal_measure_exchange
#print axioms setIntegral_sub_ge_of_two_shell_comparison

end ConvexDistancePolar

open Set MeasureTheory Metric
open scoped ENNReal

namespace ConvexDistancePolar

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Actual concentric shell exchange at a fixed metric center. Equal masses of
the exchanged shell pieces are explicit inputs; no radial density is assumed. -/
theorem distanceSecondMoment_sub_ge_concentric_shells
    (μ : Measure X) (K : Set X) (hK : MeasurableSet K) (a : X)
    (ri r ro : ℝ) (hri : 0 ≤ ri) (hro : 0 ≤ ro)
    (hKfin : μ K ≠ ∞) (hBfin : μ (closedBall a r) ≠ ∞)
    (hIvol : μ (closedBall a r \ K) = μ (closedBall a r \ closedBall a ri))
    (hOvol : μ (closedBall a ro \ closedBall a r) = μ (K \ closedBall a r))
    (hfK : IntegrableOn (fun x => dist x a ^ 2) K μ)
    (hfB : IntegrableOn (fun x => dist x a ^ 2) (closedBall a r) μ)
    (hfO : IntegrableOn (fun x => dist x a ^ 2) (closedBall a ro \ closedBall a r) μ) :
    (∫ x in closedBall a ro \ closedBall a r, dist x a ^ 2 ∂μ) -
        (∫ x in closedBall a r \ closedBall a ri, dist x a ^ 2 ∂μ) ≤
      (∫ x in K, dist x a ^ 2 ∂μ) - (∫ x in closedBall a r, dist x a ^ 2 ∂μ) := by
  let B := closedBall a r
  let I := B \ closedBall a ri
  let O := closedBall a ro \ B
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hI : MeasurableSet I := hB.diff isClosed_closedBall.measurableSet
  have hO : MeasurableSet O := isClosed_closedBall.measurableSet.diff hB
  apply setIntegral_sub_ge_of_two_shell_comparison μ K B I O hK hB hI hO hKfin hBfin hIvol hOvol
    (fun x => dist x a ^ 2) (ri ^ 2) (ro ^ 2) hfK hfB (hfB.mono_set sdiff_subset) hfO
  · intro x hx
    have hmem : x ∈ closedBall a ri := by
      by_contra h
      exact hx.2 ⟨hx.1.1,h⟩
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hmem) 2
  · intro x hx
    have hdist : ri < dist x a := not_le.mp fun h => hx.1.2 (mem_closedBall.mpr h)
    exact pow_le_pow_left₀ hri hdist.le 2
  · intro x hx
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx.1.1) 2
  · intro x hx
    have hdist : ro < dist x a := not_le.mp fun h => hx.2 ⟨mem_closedBall.mpr h,hx.1.2⟩
    exact pow_le_pow_left₀ hro hdist.le 2

#print axioms distanceSecondMoment_sub_ge_concentric_shells

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Concentric annuli of exactly the required exchanged volumes. The
real fraction δ is the mass removed from the ball divided by its full
mass. The inner radius may be zero when δ = 1. -/
theorem concentric_annuli_mass_match
    (K : Set E) (hK : MeasurableSet K) (a : E) (r : ℝ) (hr : 0 < r)
    (hd : 0 < Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    let ri := r * (1 - δ) ^ (1 / (Module.finrank ℝ E : ℝ))
    let ro := r * (1 + δ) ^ (1 / (Module.finrank ℝ E : ℝ))
    0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ri ∧ ri ≤ r ∧ r ≤ ro ∧
      (volume : Measure E) (B \ K) = (volume : Measure E) (B \ closedBall a ri) ∧
      (volume : Measure E) (closedBall a ro \ B) = (volume : Measure E) (K \ B) := by
  dsimp only
  let μ := (volume : Measure E)
  let B := closedBall a r
  let ν := μ.real B
  let δ := μ.real (B \ K) / ν
  let n := Module.finrank ℝ E
  let p := 1 / (n : ℝ)
  let ri := r * (1 - δ) ^ p
  let ro := r * (1 + δ) ^ p
  change 0 ≤ δ ∧ δ ≤ 1 ∧ 0 ≤ ri ∧ ri ≤ r ∧ r ≤ ro ∧
    μ (B \ K) = μ (B \ closedBall a ri) ∧ μ (closedBall a ro \ B) = μ (K \ B)
  have hB0 : μ B ≠ 0 := (measure_closedBall_pos μ a hr).ne'
  have hBfin : μ B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K ≠ ∞ := hvol.symm.trans_ne hBfin
  have hν : 0 < ν := ENNReal.toReal_pos hB0 hBfin
  have hδ0 : 0 ≤ δ := div_nonneg measureReal_nonneg hν.le
  have hδ1 : δ ≤ 1 := (div_le_one hν).mpr (measureReal_mono sdiff_subset hBfin)
  have hn : 0 < (n : ℝ) := by exact_mod_cast hd
  have hp : 0 ≤ p := one_div_nonneg.mpr hn.le
  have hin : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have hout : 0 ≤ 1 + δ := by linarith
  have hri : 0 ≤ ri := mul_nonneg hr.le (Real.rpow_nonneg hin _)
  have hro : 0 ≤ ro := mul_nonneg hr.le (Real.rpow_nonneg hout _)
  have hri_le : ri ≤ r := by
    have hi := Real.rpow_le_one hin (by linarith : 1 - δ ≤ 1) hp
    simpa only [ri,mul_one] using mul_le_mul_of_nonneg_left hi hr.le
  have hro_ge : r ≤ ro := by
    have ho := Real.one_le_rpow (by linarith : 1 ≤ 1 + δ) hp
    simpa only [ro,mul_one] using mul_le_mul_of_nonneg_left ho hr.le
  have hscale (s : ℝ) (hs : 0 ≤ s) :
      μ.real (closedBall a (r * s ^ p)) = s * ν := by
    have hh : (s ^ p) ^ n = s := by
      rw [← Real.rpow_mul_natCast hs, show p * (n : ℝ) = 1 from div_mul_cancel₀ 1 hn.ne',
        Real.rpow_one]
    rw [Measure.addHaar_real_closedBall' μ a (mul_nonneg hr.le (Real.rpow_nonneg hs _)),
      mul_pow, hh]
    change r ^ n * s * μ.real (closedBall (0 : E) 1) = s * μ.real (closedBall a r)
    rw [Measure.addHaar_real_closedBall' μ a hr.le]
    ring
  have hδν : δ * ν = μ.real (B \ K) := div_mul_cancel₀ _ hν.ne'
  have hBrem : μ (B \ K) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hKadd : μ (K \ B) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hOutfin : μ (closedBall a ro) ≠ ∞ := measure_closedBall_lt_top.ne
  have hSwap : μ (B \ K) = μ (K \ B) := measure_sdiff_symm
    isClosed_closedBall.measurableSet.nullMeasurableSet hK.nullMeasurableSet hvol
    (measure_ne_top_of_subset inter_subset_left hBfin)
  have hSwapReal : μ.real (B \ K) = μ.real (K \ B) := congrArg ENNReal.toReal hSwap
  refine ⟨hδ0,hδ1,hri,hri_le,hro_ge,?_,?_⟩
  · apply (measureReal_eq_measureReal_iff hBrem
      (measure_ne_top_of_subset sdiff_subset hBfin)).mp
    rw [measureReal_sdiff (closedBall_subset_closedBall hri_le)
      isClosed_closedBall.measurableSet hBfin, hscale _ hin, ← hδν]
    change δ * ν = ν - (1 - δ) * ν
    ring
  · apply (measureReal_eq_measureReal_iff
      (measure_ne_top_of_subset sdiff_subset hOutfin) hKadd).mp
    rw [measureReal_sdiff (closedBall_subset_closedBall hro_ge)
      isClosed_closedBall.measurableSet hOutfin, hscale _ hout, ← hSwapReal, ← hδν]
    change (1 + δ) * ν - ν = δ * ν
    ring

#print axioms concentric_annuli_mass_match

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory intervalIntegral
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact unnormalized second radial moment on a genuine Euclidean closed ball. -/
theorem integral_norm_sq_closedBall_center_zero (r : ℝ)
    (hr : 0 ≤ r) (hd : 0 < Module.finrank ℝ E) :
    (∫ x : E in closedBall (0 : E) r, ‖x‖ ^ 2) =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        ((volume : Measure E).real (closedBall (0 : E) r)) * r ^ 2 := by
  let n := Module.finrank ℝ E
  let μ := (volume : Measure E)
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  let F := (Iic r).indicator (fun y : ℝ => y ^ 2)
  have hEq : (∫ x : E in closedBall (0 : E) r, ‖x‖ ^ 2 ∂μ) =
      ∫ x : E, F ‖x‖ ∂μ := by
    rw [← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
    apply MeasureTheory.integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change (closedBall (0 : E) r).indicator (fun x : E => ‖x‖ ^ 2) x =
      (Iic r).indicator (fun y : ℝ => y ^ 2) ‖x‖
    have hiff : x ∈ closedBall (0 : E) r ↔ ‖x‖ ∈ Iic r := by
      simp only [mem_closedBall, dist_zero_right, mem_Iic]
    by_cases h : x ∈ closedBall (0 : E) r
    · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
  have hPow (y : ℝ) : y ^ (n - 1) * F y =
      (Iic r).indicator (fun y : ℝ => y ^ (n + 1)) y := by
    by_cases h : y ∈ Iic r
    · rw [show F y = y ^ 2 from indicator_of_mem h _, indicator_of_mem h, ← pow_add]
      rw [show n - 1 + 2 = n + 1 by omega]
    · rw [show F y = 0 from indicator_of_notMem h _, indicator_of_notMem h, mul_zero]
  have hInt : (∫ y in Ioi (0 : ℝ), y ^ (n - 1) * F y) =
      r ^ (n + 2) / ((n : ℝ) + 2) := by
    simp_rw [hPow]
    rw [MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, ← integral_of_le hr, integral_pow]
    norm_num [show n + 1 + 1 = n + 2 by omega, zero_pow (show n + 2 ≠ 0 by omega)]
    congr 1
    ring
  change (∫ x : E in closedBall (0 : E) r, ‖x‖ ^ 2 ∂μ) =
    ((n : ℝ) / ((n : ℝ) + 2)) * μ.real (closedBall (0 : E) r) * r ^ 2
  rw [hEq, integral_fun_norm_addHaar μ F]
  simp only [nsmul_eq_mul, smul_eq_mul]
  change (n : ℝ) * (μ.real (ball (0 : E) 1) * (∫ y in Ioi (0 : ℝ), y ^ (n - 1) * F y)) = _
  rw [hInt, Measure.addHaar_real_closedBall μ (0 : E) hr, show r ^ (n + 2) = r ^ n * r ^ 2 from
    pow_add r n 2]
  ring

/-- Translating the ball transfers its exact second moment about the translated center. -/
theorem integral_dist_sq_closedBall (a : E) (r : ℝ) (hr : 0 ≤ r)
    (hd : 0 < Module.finrank ℝ E) :
    (∫ x : E in closedBall a r, dist x a ^ 2) =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
        ((volume : Measure E).real (closedBall a r)) * r ^ 2 := by
  let μ := (volume : Measure E)
  let f : E → E := fun x => a + x
  have hf : Measurable f := by fun_prop
  have hPres : μ.map f = μ := by
    ext T hT
    rw [Measure.map_apply hf hT]
    exact measure_preimage_add μ a T
  have hpre : f ⁻¹' closedBall a r = closedBall (0 : E) r := by
    ext x
    simp [f, dist_eq_norm]
  have hmap : (μ.restrict (closedBall (0 : E) r)).map f = μ.restrict (closedBall a r) := by
    rw [← hpre, ← Measure.restrict_map hf isClosed_closedBall.measurableSet, hPres]
  change (∫ x : E, dist x a ^ 2 ∂μ.restrict (closedBall a r)) =
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) *
      μ.real (closedBall a r) * r ^ 2
  rw [← hmap, integral_map hf.aemeasurable (by fun_prop)]
  simp only [f, dist_eq_norm, add_sub_cancel_left]
  rw [integral_norm_sq_closedBall_center_zero r hr hd,
    Measure.addHaar_real_closedBall μ (0 : E) hr, Measure.addHaar_real_closedBall μ a hr]

#print axioms integral_norm_sq_closedBall_center_zero
#print axioms integral_dist_sq_closedBall

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Topology
namespace ConvexDistancePolar

theorem two_shell_neg_power_midpoint {e x : ℝ} (he : e≤0) (hx0 : 0≤x) (hx1 : x<1) :
    2≤(1+x)^e+(1-x)^e := by
  have hp : 0<1+x := by linarith
  have hm : 0<1-x := by linarith
  have hprod : 0<(1+x)*(1-x) := mul_pos hp hm
  have hprod1 : (1+x)*(1-x)≤1 := by nlinarith [sq_nonneg x]
  have hpow : 1≤((1+x)*(1-x))^e := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hprod hprod1 he
  rw [Real.mul_rpow hp.le hm.le] at hpow
  have hA := Real.rpow_nonneg hp.le e
  have hB := Real.rpow_nonneg hm.le e
  have hsq : 4≤((1+x)^e+(1-x)^e)^2 := by nlinarith [sq_nonneg ((1+x)^e-(1-x)^e)]
  exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (by positivity : 0≤(1+x)^e+(1-x)^e)).1 (by norm_num; exact hsq)

/-- A scalar lower bound for the two adjacent radial shells.
The exponent range includes the dimensions at least two. -/
theorem two_shell_scalar_lt_one {a x : ℝ} (ha1 : 1<a) (ha2 : a≤2) (hx0 : 0≤x) (hx1 : x<1) :
    a*(a-1)*x^2≤(1+x)^a+(1-x)^a-2 := by
  let f (y : ℝ) := (1+y)^a+(1-y)^a-2-a*(a-1)*y^2
  let g (y : ℝ) := a*((1+y)^(a-1)-(1-y)^(a-1))-2*a*(a-1)*y
  let gp (y : ℝ) := a*(a-1)*((1+y)^(a-2)+(1-y)^(a-2)-2)
  have hfd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt f (g y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have h3 := ((hasDerivAt_id y).pow 2).const_mul (a*(a-1))
    have hh := ((h1.add h2).sub_const 2).sub h3
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [f,g,Function.comp_def]) | (dsimp [f,g,Function.comp_def]; ring)
  have hgd (y : ℝ) (hy : y∈Icc (0:ℝ) x) : HasDerivAt g (gp y) y := by
    have hp : 0<1+y := by linarith [hy.1]
    have hm : 0<1-y := by linarith [hy.2]
    have h1 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hp.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
    have h2 := (Real.hasDerivAt_rpow_const (p:=a-1) (Or.inl hm.ne')).comp y
      ((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y))
    have hh := ((h1.sub h2).const_mul a).sub ((hasDerivAt_id y).const_mul (2*a*(a-1)))
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]) | (dsimp [g,gp,Function.comp_def]; try rw [show a-1-1=a-2 by ring]; ring)
  have hgmono : MonotoneOn g (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hgd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hgd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hgd y hmem).deriv]
      exact mul_nonneg (by nlinarith) (sub_nonneg.mpr
        (two_shell_neg_power_midpoint (by linarith : a-2≤0) hmem.1 (hmem.2.trans_lt hx1)))
  have hgnonneg (y : ℝ) (hy : y∈Icc (0:ℝ) x) : 0≤g y := by
    have h := hgmono (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx0⟩) hy hy.1
    simpa [g] using h
  have hfmono : MonotoneOn f (Icc (0:ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (hfd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hfd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hmem := interior_subset hy
      rw [(hfd y hmem).deriv]
      exact hgnonneg y hmem
  have h := hfmono (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x∈Icc (0:ℝ) x from ⟨hx0,le_rfl⟩) hx0
  have hf0 : f 0=0 := by norm_num [f]
  rw [hf0] at h
  have h' : 0≤f x := h
  dsimp [f] at h'
  linarith

theorem two_shell_scalar {a x : ℝ} (ha1 : 1<a) (ha2 : a≤2) (hx0 : 0≤x) (hx1 : x≤1) :
    a*(a-1)*x^2≤(1+x)^a+(1-x)^a-2 := by
  rcases lt_or_eq_of_le hx1 with h|rfl
  · exact two_shell_scalar_lt_one ha1 ha2 hx0 h
  let f (y : ℝ) := (1+y)^a+(1-y)^a-2-a*(a-1)*y^2
  have hc : Continuous f := by
    have hr : Continuous (fun x : ℝ => x^a) := Real.continuous_rpow_const (by linarith : 0≤a)
    unfold f
    fun_prop
  have hn : ∀ᶠ y : ℝ in 𝓝[<] (1:ℝ), 0≤f y := by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (1:ℝ)),
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with y hy hy0
    have h := two_shell_scalar_lt_one ha1 ha2 hy0.le hy
    dsimp [f]
    linarith
  have h : 0≤f 1 := le_of_tendsto_of_tendsto tendsto_const_nhds hc.continuousAt.continuousWithinAt hn
  dsimp [f] at h
  linarith

#print axioms two_shell_neg_power_midpoint
#print axioms two_shell_scalar
end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrableOn_dist_sq_of_subset_closedBall
    (S : Set E) (hS : MeasurableSet S) (a : E) (R : ℝ)
    (hsub : S ⊆ closedBall a R) (hfin : (volume : Measure E) S ≠ ∞) :
    IntegrableOn (fun x : E => dist x a ^ 2) S volume := by
  let μ := (volume : Measure E).restrict S
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hf : Continuous (fun x : E => dist x a ^ 2) := by fun_prop
  apply Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable (R ^ 2)
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp (hsub hx)) 2

/-- Actual unnormalized Haar moment deficit at a fixed center; the competitor
need not be convex or centered. The exact constant shown is a lower bound. -/
theorem haar_dist_secondMoment_deficit_ge_twoShell_quadratic
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 2 ≤ Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    (volume : Measure E).real B * r ^ 2 * (2 / (Module.finrank ℝ E : ℝ)) * δ ^ 2 ≤
      (∫ x : E in K, dist x a ^ 2) - (∫ x : E in B, dist x a ^ 2) := by
  dsimp only
  let μ := (volume : Measure E)
  let B := closedBall a r
  let ν := μ.real B
  let δ := μ.real (B \ K) / ν
  let n := Module.finrank ℝ E
  let d := (n : ℝ)
  let p := 1/d
  let k := 1+2/d
  let ri := r * (1-δ)^p
  let ro := r * (1+δ)^p
  let C := (d/(d+2))*ν*r^2
  let Q (S : Set E) := ∫ x : E in S, dist x a ^ 2 ∂μ
  change ν * r ^ 2 * (2/d) * δ ^ 2 ≤ Q K - Q B
  have hdN : 0 < n := by dsimp [n]; omega
  have hdR : 0 < d := by
    change 0 < (n : ℝ)
    exact_mod_cast hdN
  have hd2 : 2 ≤ d := by
    change 2 ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hd
  have hd2ne : d + 2 ≠ 0 := by linarith
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K ≠ ∞ := hvol.symm.trans_ne hBfin
  obtain ⟨hδ0,hδ1,hri,hri_le,hro_ge,hIvol,hOvol⟩ :=
    concentric_annuli_mass_match K hK a r hr hdN hvol
  obtain ⟨R,hKR⟩ := hb.subset_closedBall a
  have hfK := integrableOn_dist_sq_of_subset_closedBall K hK a R hKR hKfin
  have hfB := integrableOn_dist_sq_of_subset_closedBall B hB a r (Subset.rfl) hBfin
  have hro : 0 ≤ ro := hr.le.trans hro_ge
  have hfBo := integrableOn_dist_sq_of_subset_closedBall (closedBall a ro)
    isClosed_closedBall.measurableSet a ro (Subset.rfl) measure_closedBall_lt_top.ne
  have hgeom := distanceSecondMoment_sub_ge_concentric_shells μ K hK a ri r ro hri hro
    hKfin hBfin hIvol hOvol hfK hfB (hfBo.mono_set sdiff_subset)
  change Q (closedBall a ro \ B) - Q (B \ closedBall a ri) ≤ Q K - Q B at hgeom
  have hIo : Q (closedBall a ro \ B) = Q (closedBall a ro) - Q B :=
    setIntegral_sdiff hB hfBo (closedBall_subset_closedBall hro_ge)
  have hIi : Q (B \ closedBall a ri) = Q B - Q (closedBall a ri) :=
    setIntegral_sdiff isClosed_closedBall.measurableSet hfB (closedBall_subset_closedBall hri_le)
  have hQBall : Q B = C := integral_dist_sq_closedBall a r hr.le hdN
  have hVol (s : ℝ) (hs : 0 ≤ s) :
      μ.real (closedBall a (r*s^p)) = s*ν := by
    have hh : (s^p)^n = s := by
      rw [← Real.rpow_mul_natCast hs, show p * (n : ℝ) = 1 from div_mul_cancel₀ 1 hdR.ne',
        Real.rpow_one]
    rw [Measure.addHaar_real_closedBall' μ a (mul_nonneg hr.le (Real.rpow_nonneg hs _)),
      mul_pow, hh]
    change r^n*s*μ.real (closedBall (0 : E) 1) = s*μ.real (closedBall a r)
    rw [Measure.addHaar_real_closedBall' μ a hr.le]
    ring
  have hQScale (s : ℝ) (hs : 0 ≤ s) : Q (closedBall a (r*s^p)) = C*s^k := by
    change (∫ x : E in closedBall a (r*s^p), dist x a ^ 2) = C*s^k
    rw [integral_dist_sq_closedBall a _ (mul_nonneg hr.le (Real.rpow_nonneg hs _)) hdN,
      hVol s hs, mul_pow]
    have hsPow : (s^p)^2 = s^(2/d) := by
      rw [← Real.rpow_mul_natCast hs]
      congr 1
      dsimp [p]
      ring
    rw [hsPow, show s^k = s * s^(2/d) by
      rw [show k = 1+2/d from rfl, Real.rpow_add_of_nonneg hs zero_le_one (div_nonneg zero_le_two hdR.le),
        Real.rpow_one]]
    change d/(d+2)*(s*ν)*(r^2*s^(2/d)) = _
    dsimp [C]
    ring
  have hin : 0 ≤ 1-δ := sub_nonneg.mpr hδ1
  have hout : 0 ≤ 1+δ := by linarith
  have hQo : Q (closedBall a ro) = C*(1+δ)^k := hQScale (1+δ) hout
  have hQi : Q (closedBall a ri) = C*(1-δ)^k := hQScale (1-δ) hin
  rw [hIo,hIi,hQBall,hQo,hQi] at hgeom
  have hk1 : 1 < k := lt_add_of_pos_right 1 (div_pos zero_lt_two hdR)
  have hk2 : k ≤ 2 := by
    have h : 2 / d ≤ 1 := (div_le_one hdR).mpr hd2
    dsimp [k]
    linarith
  have hscalar := two_shell_scalar hk1 hk2 hδ0 hδ1
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (div_nonneg hdR.le (by linarith)) measureReal_nonneg)
    (sq_nonneg _)
  calc
    _ = C * (k * (k - 1) * δ^2) := by
      dsimp [C,k]
      field_simp [hdR.ne',hd2ne]; ring
    _ ≤ C*((1+δ)^k+(1-δ)^k-2) := mul_le_mul_of_nonneg_left hscalar hC
    _ = (C*(1+δ)^k-C)-(C-C*(1-δ)^k) := by ring
    _ ≤ Q K - Q B := by simpa only [hQBall] using hgeom

#print axioms haar_dist_secondMoment_deficit_ge_twoShell_quadratic

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized restriction of ambient Haar volume, without any dependency on
the convex optimization modules. -/
noncomputable def haarUniform (S : Set E) : Measure E :=
  ((volume : Measure E) S)⁻¹ • (volume : Measure E).restrict S

theorem haarUniform_dist_sq_eq_raw (S : Set E) (a : E) :
    (∫ x : E, dist x a ^ 2 ∂haarUniform S) =
      ((volume : Measure E).real S)⁻¹ * (∫ x : E in S, dist x a ^ 2) := by
  change _ = ((volume : Measure E) S).toReal⁻¹ * (∫ x : E in S, dist x a ^ 2)
  rw [haarUniform, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

theorem haarUniform_closedBall_dist_sq (a : E) (r : ℝ) (hr : 0 < r)
    (hd : 0 < Module.finrank ℝ E) :
    (∫ x : E, dist x a ^ 2 ∂haarUniform (closedBall a r)) =
      (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2) * r ^ 2 := by
  let B := closedBall a r
  let ν := (volume : Measure E).real B
  have hν : 0 < ν := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) a hr).ne' measure_closedBall_lt_top.ne
  rw [haarUniform_dist_sq_eq_raw, integral_dist_sq_closedBall a r hr.le hd]
  change ν⁻¹ * (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * ν * r^2) = _
  calc
    _ = (ν⁻¹ * ν) * (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r^2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hν.ne', one_mul]

/-- Actual normalized second radial moment stability at a fixed center. The
competitor is only required to be bounded and measurable; not necessarily convex. -/
theorem haarUniform_dist_secondMoment_deficit_ge_twoShell_quadratic
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 2 ≤ Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    r ^ 2 * (2 / (Module.finrank ℝ E : ℝ)) * δ ^ 2 ≤
      (∫ x : E, dist x a ^ 2 ∂haarUniform K) -
        (∫ x : E, dist x a ^ 2 ∂haarUniform B) := by
  dsimp only
  let B := closedBall a r
  let ν := (volume : Measure E).real B
  let δ := (volume : Measure E).real (B \ K) / ν
  have hν : 0 < ν := ENNReal.toReal_pos
    (measure_closedBall_pos (volume : Measure E) a hr).ne' measure_closedBall_lt_top.ne
  have hνK : (volume : Measure E).real K = ν := congrArg ENNReal.toReal hvol.symm
  have hraw := haar_dist_secondMoment_deficit_ge_twoShell_quadratic K hK hb a r hr hd hvol
  change r^2 * (2 / (Module.finrank ℝ E : ℝ)) * δ^2 ≤
    (∫ x : E, dist x a ^ 2 ∂haarUniform K) - (∫ x : E, dist x a ^ 2 ∂haarUniform B)
  rw [haarUniform_dist_sq_eq_raw, haarUniform_dist_sq_eq_raw, hνK, ← mul_sub]
  change _ ≤ ν⁻¹ * ((∫ x : E in K, dist x a ^ 2) - ∫ x : E in B, dist x a ^ 2)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hν).mpr
  calc
    _ = ν * r^2 * (2 / (Module.finrank ℝ E : ℝ)) * δ^2 := by ring
    _ ≤ _ := hraw

#print axioms haarUniform_dist_sq_eq_raw
#print axioms haarUniform_closedBall_dist_sq
#print axioms haarUniform_dist_secondMoment_deficit_ge_twoShell_quadratic

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Definitionally the actual IID pair-distance variance. -/
noncomputable def haarPairDistanceVariance (μ : Measure E) : ℝ :=
  (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂μ.prod μ) -
    (∫ p : E × E, ‖p.1 - p.2‖ ∂μ.prod μ) ^ 2

theorem haarUniform_probability (S : Set E) (h0 : (volume : Measure E) S ≠ 0)
    (hfin : (volume : Measure E) S ≠ ∞) : IsProbabilityMeasure (haarUniform S) := ⟨by
  rw [haarUniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 hfin]⟩

/-- The closed-ball expression is the variance of the actual L² pair distance. -/
theorem haarPairDistanceVariance_closedBall_nonneg (a : E) (r : ℝ) (hr : 0 < r) :
    0 ≤ haarPairDistanceVariance (haarUniform (closedBall a r)) := by
  let B := closedBall a r
  let μ := haarUniform B
  let f (p : E × E) := ‖p.1 - p.2‖
  let _ : IsProbabilityMeasure μ := haarUniform_probability B
    (measure_closedBall_pos volume a hr).ne' measure_closedBall_lt_top.ne
  have hμ : ∀ᵐ x ∂μ, x ∈ B := by
    change ∀ᵐ x ∂haarUniform B, x ∈ B
    rw [haarUniform, ← Measure.restrict_smul]
    exact ae_restrict_mem isClosed_closedBall.measurableSet
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hμ
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hμ
  have hcont : Continuous f := by unfold f; fun_prop
  have hLp : MemLp f 2 (μ.prod μ) := by
    apply MemLp.of_bound hcont.stronglyMeasurable.aestronglyMeasurable (2*r)
    filter_upwards [h1,h2] with p hp hq
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖p.1 - p.2‖ ≤ 2*r
    rw [← dist_eq_norm]
    have ht := dist_triangle p.1 a p.2
    rw [dist_comm a p.2] at ht
    exact ht.trans ((add_le_add (mem_closedBall.mp hp) (mem_closedBall.mp hq)).trans_eq (two_mul r).symm)
  have hh : ProbabilityTheory.variance f (μ.prod μ) = haarPairDistanceVariance μ := by
    rw [ProbabilityTheory.variance_eq_sub hLp]
    unfold haarPairDistanceVariance
    simp only [f, Pi.pow_apply]
  exact hh ▸ ProbabilityTheory.variance_nonneg f (μ.prod μ)

/-- Algebraic gap once first comparison is strengthened to compare the ratio
of variance to the second radial moment. -/
theorem variance_gap_of_cross_moment_and_deficit
    {d r δ VK VB mK mB : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hVB : 0 ≤ VB) (hmB : mB = (d / (d + 2)) * r ^ 2)
    (hcross : VB * mK ≤ VK * mB)
    (hdef : r ^ 2 * (2 / d) * δ ^ 2 ≤ mK - mB) :
    (2 * (d + 2) / d ^ 2) * VB * δ ^ 2 ≤ VK - VB := by
  have hd2 : 0 < d + 2 := by linarith
  have hBpos : 0 < mB := by rw [hmB]; exact mul_pos (div_pos hd hd2) (pow_pos hr 2)
  have hprod : ((2 * (d + 2) / d ^ 2) * VB * δ ^ 2) * mB =
      VB * (r ^ 2 * (2 / d) * δ ^ 2) := by
    rw [hmB]
    field_simp [hd.ne',hd2.ne']
  apply (mul_le_mul_iff_left₀ hBpos).mp
  rw [hprod, sub_mul]
  have h := mul_le_mul_of_nonneg_left hdef hVB
  nlinarith only [h,hcross]

/-- Actual quantitative variance bound conditional only on the strengthened
cross-moment comparison, which may be proved by a separate geometric argument. -/
theorem haarPairDistanceVariance_deficit_of_cross_moment
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 2 ≤ Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K)
    (hcross :
      haarPairDistanceVariance (haarUniform (closedBall a r)) *
          (∫ x : E, dist x a ^ 2 ∂haarUniform K) ≤
        haarPairDistanceVariance (haarUniform K) *
          (∫ x : E, dist x a ^ 2 ∂haarUniform (closedBall a r))) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    (2 * ((Module.finrank ℝ E : ℝ) + 2) / (Module.finrank ℝ E : ℝ)^2) *
        haarPairDistanceVariance (haarUniform B) * δ^2 ≤
      haarPairDistanceVariance (haarUniform K) - haarPairDistanceVariance (haarUniform B) := by
  have hdN : 0 < Module.finrank ℝ E := by omega
  have hdR : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdN
  exact variance_gap_of_cross_moment_and_deficit hdR hr
    (haarPairDistanceVariance_closedBall_nonneg a r hr) (haarUniform_closedBall_dist_sq a r hr hdN) hcross
    (haarUniform_dist_secondMoment_deficit_ge_twoShell_quadratic K hK hb a r hr hd hvol)

#print axioms haarPairDistanceVariance_closedBall_nonneg
#print axioms variance_gap_of_cross_moment_and_deficit
#print axioms haarPairDistanceVariance_deficit_of_cross_moment

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_convex_centroid_ball_variance_quadratic_deficit_of_sameMoment
    (K : Set E) (hK : MeasurableSet K) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞)
    (hd : 4 ≤ Module.finrank ℝ E) (hAnalytic : SameMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (2 * ((Module.finrank ℝ E : ℝ) + 2) / (Module.finrank ℝ E : ℝ) ^ 2) *
            pairDistanceVariance (normalizedVolume B) * δ ^ 2 ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hcross⟩ := convex_finiteVolume_variance_secondMoment_ge_centroid_ball_of_sameMoment
    K hConv hvol hfin hd hAnalytic
  have hb := convex_isBounded_of_positive_finite_volume K hK hConv hvol hfin
  let B := closedBall a r
  have hcross' :
      haarPairDistanceVariance (haarUniform B) * (∫ x : E, dist x a ^ 2 ∂haarUniform K) ≤
        haarPairDistanceVariance (haarUniform K) * (∫ x : E, dist x a ^ 2 ∂haarUniform B) := by
    change pairDistanceVariance (normalizedVolume B) * (∫ x : E, dist x a ^ 2 ∂normalizedVolume K) ≤
      pairDistanceVariance (normalizedVolume K) * (∫ x : E, dist x a ^ 2 ∂normalizedVolume B)
    simpa only [dist_eq_norm] using hcross
  exact ⟨r,hr,hV,haarPairDistanceVariance_deficit_of_cross_moment K hK hb a r hr (by omega) hV hcross'⟩

/-- Actual pair-distance variance has a quadratic gap on arbitrary convex
bodies of the same positive finite volume in dimension at least four.
Here δ is the missing fraction of the equal-volume centroid ball. -/
theorem convex_centroid_ball_variance_quadratic_deficit_of_sameMoment
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 4 ≤ Module.finrank ℝ E) (hAnalytic : SameMomentVarianceComparison E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (2 * ((Module.finrank ℝ E : ℝ) + 2) / (Module.finrank ℝ E : ℝ) ^ 2) *
            pairDistanceVariance (normalizedVolume B) * δ ^ 2 ≤
          pairDistanceVariance (normalizedVolume K) -
            pairDistanceVariance (normalizedVolume B) := by
  have hae : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hConv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hdiff (S : Set E) : (volume : Measure E).real (S \ closure K) =
      (volume : Measure E).real (S \ K) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    change (x ∈ S ∧ x ∉ closure K) = (x ∈ S ∧ x ∉ K)
    exact congrArg (fun p : Prop => x ∈ S ∧ ¬p) hx
  obtain ⟨hmap,hV⟩ := normalizedVolume_convex_closure K hConv
  obtain ⟨r,hr,hBall,hGap⟩ := measurable_convex_centroid_ball_variance_quadratic_deficit_of_sameMoment
    (closure K) isClosed_closure.measurableSet hConv.closure (hV.trans_ne hvol) (hV.trans_ne hfin) hd hAnalytic
  rw [hmap,hV] at hBall
  rw [hmap, hdiff] at hGap
  exact ⟨r,hr,hBall,hGap⟩

#print axioms measurable_convex_centroid_ball_variance_quadratic_deficit_of_sameMoment
#print axioms convex_centroid_ball_variance_quadratic_deficit_of_sameMoment

end ConvexDistancePolar


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actual_convex_centroid_ball_variance_quadratic_deficit
    (K : Set E) (hConv : Convex ℝ K) (hvol : (volume : Measure E) K ≠ 0)
    (hfin : (volume : Measure E) K ≠ ∞) (hd : 4 ≤ Module.finrank ℝ E) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
      (volume : Measure E) B = (volume : Measure E) K ∧
        (2 * ((Module.finrank ℝ E : ℝ) + 2) / (Module.finrank ℝ E : ℝ) ^ 2) *
            VarianceCut.pairDistanceVariance (normalizedVolume B) * δ ^ 2 ≤
          VarianceCut.pairDistanceVariance (normalizedVolume K) -
            VarianceCut.pairDistanceVariance (normalizedVolume B) := by
  exact convex_centroid_ball_variance_quadratic_deficit_of_sameMoment K hConv hvol hfin hd
    VarianceMixture.pair_variance_ge_of_radius_law_sameMoment

#print axioms actual_convex_centroid_ball_variance_quadratic_deficit
end ConvexDistancePolar
