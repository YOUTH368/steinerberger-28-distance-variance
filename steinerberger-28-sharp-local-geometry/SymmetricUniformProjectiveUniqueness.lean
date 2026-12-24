/- SPDX-License-Identifier: MIT -/
import SymmetricNearApexUniqueness
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform version of projective rigidity: for every angular tolerance ε,
there is a positive relative radial height tolerance η such that every
direction within that tolerance of maximal height is eventually within
ε√h of the entire unoriented attaining axis. Both sign branches use the
true calibrated uniform profile. -/
theorem symmetric_asymptotic_optimal_near_apex_projective_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ ε:ℝ,0<ε →
    ∃ η:ℝ,0<η ∧ ∀ᶠ i in l, ∀ (f:E) (debt:ℝ),
      ‖f‖=1 → 0≤debt → debt≤η →
      (1+unitHausdorff (K i)*(1-debt))•f∈closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖<ε*Real.sqrt (unitHausdorff (K i)) := by
  let H := fun i=>unitHausdorff (K i)
  let en := fun i=> -e i
  have hen : ∀ i,‖en i‖=1 := by intro i; change ‖-e i‖=1; simpa only [norm_neg] using he i
  have hApexN : ∀ᶠ i in l,(1+unitHausdorff (K i))•en i∈closure (K i) := by
    filter_upwards [hApex,hSym] with i hp hs
    change (1+unitHausdorff (K i))•(-e i)∈closure (K i)
    rw [smul_neg]
    exact originSymmetric_closure (K i) hs _ hp
  have hSep := symmetric_asymptotic_optimal_near_apex_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hR : calibratedRadius (Module.finrank ℝ E:ℝ)≤16 := by
    let d : ℝ := Module.finrank ℝ E
    have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
    have hd0 : 0<d := by linarith
    have hT2 : (calibratedRadius d)^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
    have hTle : (calibratedRadius d)^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    have hT0 : 0≤calibratedRadius d := Real.sqrt_nonneg _
    change calibratedRadius d≤16
    nlinarith
  intro ε hε
  let σ := min (ε/4) 1
  have hσ : 0<σ := lt_min (by positivity) zero_lt_one
  refine ⟨σ/4,by positivity,?_⟩
  have hProf := symmetric_asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
    16 hR (σ/4) (by positivity)
  have hProfN := symmetric_asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio en hen hApexN
    16 hR (σ/4) (by positivity)
  have hSmallσ := hH.eventually (Iio_mem_nhds (show 0<σ/8192 by positivity))
  filter_upwards [hSep,hProf,hProfN,hSmall,hSmallσ,hPos,hAdm] with i hsep hprof hprofN hs hsσ hp ha
  intro f debt hf hdn hdσ hn
  let r := 1+H i*(1-debt)
  have hdhalf : debt≤1/2 := by
    have hσ1 : σ≤1 := min_le_right _ _
    linarith
  have hrlo : 1+H i/2≤r := by
    unfold r
    nlinarith [mul_nonneg hp.le (show 0≤1/2-debt by linarith)]
  have hδhi := hsep f r hf hrlo hn
  by_contra! hδlo
  rcases ha with ⟨hcv,hV,hcenter⟩
  let C := closure (K i)
  let B := closedBall (0:E) 1
  obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
  have hVC : (volume:Measure E) B=(volume:Measure E) C := hV.trans hVol.symm
  have hC0 : (volume:Measure E) C≠0 := hVC.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hCt : (volume:Measure E) C≠∞ := hVC.symm.trans_ne measure_closedBall_lt_top.ne
  have hbC := convex_isBounded_of_positive_finite_volume C isClosed_closure.measurableSet hcv.closure hC0 hCt
  have hcC : IsCompact C := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbC⟩
  have hsE : ε*Real.sqrt (H i)≤‖e i-f‖ := hδlo.trans (min_le_left _ _)
  have hsN : ε*Real.sqrt (H i)≤‖(-e i)-f‖ := hδlo.trans (min_le_right _ _)
  by_cases hnear : ‖e i-f‖≤‖(-e i)-f‖
  · rw [min_eq_left hnear] at hδhi
    obtain ⟨y,hy,hgap⟩ := near_second_apex_actual_profile_gap C hcC hd (e i) f (he i) hf
      hp hs.le hε hδhi hsE hdn hdhalf (rfl : r=1+H i*(1-debt)) hn
    have hpr := (abs_lt.mp (hprof y hy)).2
    change H i<σ/8192 at hsσ
    change σ-debt-2048*H i≤_ at hgap
    linarith only [hgap,hpr,hsσ,hdσ,hσ]
  · rw [min_eq_right (le_of_not_ge hnear)] at hδhi
    obtain ⟨y,hy,hgap⟩ := near_second_apex_actual_profile_gap C hcC hd (en i) f (hen i) hf
      hp hs.le hε hδhi hsN hdn hdhalf (rfl : r=1+H i*(1-debt)) hn
    have hpr := (abs_lt.mp (hprofN y hy)).2
    change H i<σ/8192 at hsσ
    change σ-debt-2048*H i≤_ at hgap
    linarith only [hgap,hpr,hsσ,hdσ,hσ]

theorem symmetric_asymptotic_optimal_exact_apex_projective_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) :
    ∀ ε:ℝ,0<ε → ∀ᶠ i in l, ∀ f:E, ‖f‖=1 →
      (1+unitHausdorff (K i))•f∈closure (K i) →
      min ‖e i-f‖ ‖(-e i)-f‖<ε*Real.sqrt (unitHausdorff (K i)) := by
  intro ε hε
  obtain ⟨η,hη,hNear⟩ := symmetric_asymptotic_optimal_near_apex_projective_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex ε hε
  filter_upwards [hNear] with i hi
  intro f hf hfApex
  have H := hi f 0 hf le_rfl hη.le (by simpa only [sub_zero,mul_one] using hfApex)
  exact H
end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_near_apex_projective_uniform
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_exact_apex_projective_uniform
