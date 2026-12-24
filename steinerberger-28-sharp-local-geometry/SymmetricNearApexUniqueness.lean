/- SPDX-License-Identifier: MIT -/
import SymmetricNearApexDirections
import SymmetricAsymptoticFullUniform
import OutwardNearApexActualGap
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Near-attaining outward directions (relative radial height deficit o(h))
cluster at o(√h) in projective chord distance from ANY exact attaining
antipodal pair. No extra assumptions on the varying directions or the
body beyond actual symmetric variance optimality. -/
theorem symmetric_asymptotic_optimal_near_apex_projective_little_o
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e f:ι→E) (he:∀ i,‖e i‖=1) (hf:∀ i,‖f i‖=1)
    (debt:ι→ℝ) (hd0:∀ᶠ i in l,0≤debt i) (hdLim:Tendsto debt l (𝓝 0))
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (hNear:∀ᶠ i in l,(1+unitHausdorff (K i)*(1-debt i))•f i∈closure (K i)) :
    Tendsto (fun i=>min ‖e i-f i‖ ‖(-e i)-f i‖/Real.sqrt (unitHausdorff (K i))) l (𝓝 0) := by
  let g := fun i=>if ‖e i-f i‖≤‖(-e i)-f i‖ then e i else -e i
  have hg : ∀ i,‖g i‖=1 := by
    intro i
    unfold g
    split
    · exact he i
    · simpa only [norm_neg] using he i
  have hmin (i:ι) : ‖g i-f i‖=min ‖e i-f i‖ ‖(-e i)-f i‖ := by
    unfold g
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hgApex : ∀ᶠ i in l,(1+unitHausdorff (K i))•g i∈closure (K i) := by
    filter_upwards [hApex,hSym] with i ha hs
    unfold g
    split
    · exact ha
    · rw [smul_neg]
      exact originSymmetric_closure (K i) hs _ ha
  simp_rw [←hmin]
  let H := fun i=>unitHausdorff (K i)
  let r := fun i=>1+H i*(1-debt i)
  have hSep := symmetric_asymptotic_optimal_near_apex_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSmall := hH.eventually (Iio_mem_nhds (show (0:ℝ)<1/64 by norm_num))
  have hDebtSmall := hdLim.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hR : calibratedRadius (Module.finrank ℝ E:ℝ)≤16 := by
    let d : ℝ := Module.finrank ℝ E
    have hd' : 2≤d := by dsimp [d]; exact_mod_cast hd
    have hd0 : 0<d := by linarith
    have hT2 : (calibratedRadius d)^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
    have hTle : (calibratedRadius d)^2≤4 := by rw [hT2]; apply (div_le_iff₀ hd0).2; linarith
    have hT0 : 0≤calibratedRadius d := Real.sqrt_nonneg _
    change calibratedRadius d≤16
    nlinarith
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := min (ε/4) 1
  have hη : 0<η := lt_min (by positivity) zero_lt_one
  have hProf := symmetric_asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio g hg hgApex
    16 hR (η/4) (by positivity)
  have hSmallη := hH.eventually (Iio_mem_nhds (show (0:ℝ)<η/8192 by positivity))
  have hDebtη := hdLim.eventually (Iio_mem_nhds (show (0:ℝ)<η/4 by positivity))
  filter_upwards [hSep,hProf,hSmall,hSmallη,hPos,hAdm,hApex,hNear,hd0,hDebtSmall,hDebtη] with i hsep hprof hs hsη hp ha hap hn hdn hds hdη
  have hrlo : 1+H i/2≤r i := by
    unfold r
    nlinarith [mul_nonneg hp.le (show 0≤1/2-debt i by linarith)]
  have hδhi := hsep (f i) (r i) (hf i) hrlo hn
  rw [←hmin] at hδhi
  have hsqrt : 0<Real.sqrt (H i) := Real.sqrt_pos.mpr hp
  have hδlt : ‖g i-f i‖<ε*Real.sqrt (H i) := by
    by_contra! hδlo
    rcases ha with ⟨hcv,hV,hcenter⟩
    let L := closure (K i)
    let B := closedBall (0:E) 1
    obtain ⟨_,hVol⟩ := normalizedVolume_convex_closure (K i) hcv
    have hVL : (volume:Measure E) B=(volume:Measure E) L := hV.trans hVol.symm
    have hL0 : (volume:Measure E) L≠0 := hVL.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
    have hLt : (volume:Measure E) L≠∞ := hVL.symm.trans_ne measure_closedBall_lt_top.ne
    have hbL := convex_isBounded_of_positive_finite_volume L isClosed_closure.measurableSet hcv.closure hL0 hLt
    have hcL : IsCompact L := isCompact_iff_isClosed_bounded.2 ⟨isClosed_closure,hbL⟩
    obtain ⟨y,hy,hgap⟩ := near_second_apex_actual_profile_gap L hcL hd (g i) (f i) (hg i) (hf i)
      hp hs.le hε hδhi hδlo hdn hds.le (rfl : r i=1+H i*(1-debt i)) hn
    have hpr := hprof y hy
    have hpr' := (abs_lt.mp hpr).2
    change H i<η/8192 at hsη
    change η-debt i-2048*H i≤_ at hgap
    linarith only [hgap,hpr',hsη,hdη,hη]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) hsqrt.le)]
  exact (div_lt_iff₀ hsqrt).2 hδlt

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_near_apex_projective_little_o
