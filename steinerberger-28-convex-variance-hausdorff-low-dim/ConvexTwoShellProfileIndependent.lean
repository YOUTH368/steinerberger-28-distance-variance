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

open Set MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw

open Set MeasureTheory Metric
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw


/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory intervalIntegral
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw

/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw
/- SPDX-License-Identifier: MIT -/

set_option warningAsError true

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ConvexDistancePolarProfileRaw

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

end ConvexDistancePolarProfileRaw
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarProfileRaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact concentric volume-exchange profile for radial second moments. -/
def twoShellProfile (d δ : ℝ) : ℝ := (1+δ)^(1+2/d)+(1-δ)^(1+2/d)-2

theorem haar_dist_secondMoment_deficit_ge_twoShell_profile
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 0 < Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * (volume : Measure E).real B * r ^ 2 *
      twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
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
  change C * ((1+δ)^k+(1-δ)^k-2) ≤ Q K - Q B
  have hdN : 0 < n := hd
  have hdR : 0 < d := by
    change 0 < (n : ℝ)
    exact_mod_cast hdN
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B ≠ ∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K ≠ ∞ := hvol.symm.trans_ne hBfin
  obtain ⟨_hδ0,hδ1,hri,hri_le,hro_ge,hIvol,hOvol⟩ :=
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
  calc
    _ = (C*(1+δ)^k-C)-(C-C*(1-δ)^k) := by ring
    _ ≤ Q K - Q B := by simpa only [hQBall] using hgeom

/-- Normalized exact radial deficit, without convexity. -/
theorem haarUniform_dist_secondMoment_deficit_ge_twoShell_profile
    (K : Set E) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (a : E) (r : ℝ) (hr : 0 < r) (hd : 0 < Module.finrank ℝ E)
    (hvol : (volume : Measure E) (closedBall a r) = (volume : Measure E) K) :
    let B := closedBall a r
    let δ := (volume : Measure E).real (B \ K) / (volume : Measure E).real B
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r^2 *
      twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
      (∫ x : E, dist x a ^ 2 ∂haarUniform K) -
        (∫ x : E, dist x a ^ 2 ∂haarUniform B) := by
  dsimp only
  let B := closedBall a r
  let ν := (volume : Measure E).real B
  let δ := (volume : Measure E).real (B \ K) / ν
  have hν : 0 < ν := ENNReal.toReal_pos
    (measure_closedBall_pos volume a hr).ne' measure_closedBall_lt_top.ne
  have hνK : (volume : Measure E).real K = ν := congrArg ENNReal.toReal hvol.symm
  have hraw := haar_dist_secondMoment_deficit_ge_twoShell_profile K hK hb a r hr hd hvol
  change ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r^2 *
    twoShellProfile (Module.finrank ℝ E : ℝ) δ ≤
    (∫ x : E, dist x a ^ 2 ∂haarUniform K) - (∫ x : E, dist x a ^ 2 ∂haarUniform B)
  rw [haarUniform_dist_sq_eq_raw, haarUniform_dist_sq_eq_raw, hνK, ← mul_sub]
  change _ ≤ ν⁻¹ * ((∫ x : E in K, dist x a ^ 2) - ∫ x : E in B, dist x a ^ 2)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hν).mpr
  calc
    _ = ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * ν * r^2 *
        twoShellProfile (Module.finrank ℝ E : ℝ) δ := by ring
    _ ≤ _ := hraw

#print axioms haar_dist_secondMoment_deficit_ge_twoShell_profile
#print axioms haarUniform_dist_secondMoment_deficit_ge_twoShell_profile
end ConvexDistancePolarProfileRaw
