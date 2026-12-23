/- SPDX-License-Identifier: MIT -/
import ConvexTwoShellProfileIndependent
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarProfileRaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The full normalized second-moment two-shell bound is attained in the
bounded measurable class at each prescribed missing-volume fraction.
The witness is an inner ball and a separate outer shell, not in general
convex; this is not sharpness of the pair-distance variance gap. -/
theorem twoShellProfile_attained_haarUniform
    (a : E) (r δ : ℝ) (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd : 0 < Module.finrank ℝ E) :
    let B := closedBall a r
    ∃ K : Set E, MeasurableSet K ∧ Bornology.IsBounded K ∧
      (volume : Measure E) K = (volume : Measure E) B ∧
      ((volume : Measure E).real (B \ K) / (volume : Measure E).real B = δ) ∧
      (∫ x : E, dist x a ^ 2 ∂haarUniform K) -
        (∫ x : E, dist x a ^ 2 ∂haarUniform B) =
        ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2)) * r^2 *
          twoShellProfile (Module.finrank ℝ E : ℝ) δ := by
  dsimp only
  let μ := (volume : Measure E)
  let B := closedBall a r
  let ν := μ.real B
  let n := Module.finrank ℝ E
  let d := (n : ℝ)
  let p := 1/d
  let k := 1+2/d
  let ri := r*(1-δ)^p
  let ro := r*(1+δ)^p
  let Bi := closedBall a ri
  let Bo := closedBall a ro
  let O := Bo \ B
  let K := Bi ∪ O
  have hdR : 0 < d := by
    change 0 < (Module.finrank ℝ E : ℝ)
    exact_mod_cast hd
  have hp : 0 ≤ p := one_div_nonneg.mpr hdR.le
  have hin : 0 ≤ 1-δ := sub_nonneg.mpr hδ1
  have hout : 0 ≤ 1+δ := by linarith
  have hri : 0 ≤ ri := mul_nonneg hr.le (Real.rpow_nonneg hin _)
  have hro : 0 ≤ ro := mul_nonneg hr.le (Real.rpow_nonneg hout _)
  have hriB : ri ≤ r := by
    have hi := Real.rpow_le_one hin (by linarith : 1-δ ≤ 1) hp
    simpa only [ri,mul_one] using mul_le_mul_of_nonneg_left hi hr.le
  have hrBo : r ≤ ro := by
    have ho := Real.one_le_rpow (by linarith : 1 ≤ 1+δ) hp
    simpa only [ro,mul_one] using mul_le_mul_of_nonneg_left ho hr.le
  have hIB : Bi ⊆ B := closedBall_subset_closedBall hriB
  have hBO : B ⊆ Bo := closedBall_subset_closedBall hrBo
  have hKsub : K ⊆ Bo := union_subset (hIB.trans hBO) sdiff_subset
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBi : MeasurableSet Bi := isClosed_closedBall.measurableSet
  have hBo : MeasurableSet Bo := isClosed_closedBall.measurableSet
  have hO : MeasurableSet O := hBo.diff hB
  have hDis : Disjoint Bi O := Set.disjoint_left.mpr fun x hxi hxo =>
    hxo.2 (hIB hxi)
  have hK : MeasurableSet K := hBi.union hO
  have hBfin : μ B ≠ ∞ := measure_closedBall_lt_top.ne
  have hBifin : μ Bi ≠ ∞ := measure_closedBall_lt_top.ne
  have hBofin : μ Bo ≠ ∞ := measure_closedBall_lt_top.ne
  have hOfin : μ O ≠ ∞ := measure_ne_top_of_subset sdiff_subset hBofin
  have hKfin : μ K ≠ ∞ := measure_ne_top_of_subset hKsub hBofin
  have hν : 0 < ν :=
    ENNReal.toReal_pos (measure_closedBall_pos μ a hr).ne' hBfin
  have hscale (s : ℝ) (hs : 0 ≤ s) :
      μ.real (closedBall a (r*s^p)) = s*ν := by
    have hh : (s^p)^n = s := by
      rw [← Real.rpow_mul_natCast hs, show p * (n : ℝ) = 1 from div_mul_cancel₀ 1 hdR.ne',
        Real.rpow_one]
    rw [Measure.addHaar_real_closedBall' μ a (mul_nonneg hr.le (Real.rpow_nonneg hs _)),
      mul_pow, hh]
    change r^n*s*μ.real (closedBall (0 : E) 1) = s*μ.real (closedBall a r)
    rw [Measure.addHaar_real_closedBall' μ a hr.le]
    ring
  have hVi : μ.real Bi = (1-δ)*ν := hscale _ hin
  have hVo : μ.real Bo = (1+δ)*ν := hscale _ hout
  have hVO : μ.real O = μ.real Bo - ν :=
    measureReal_sdiff hBO hB hBofin
  have hVK : μ.real K = ν := by
    change μ.real (Bi ∪ O) = ν
    rw [measureReal_union hDis hO hBifin hOfin,hVi,hVO,hVo]
    ring
  have hvol : μ K = μ B :=
    (measureReal_eq_measureReal_iff hKfin hBfin).mp hVK
  have hrem : B \ K = B \ Bi := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      intro hi
      exact hx.2 (Or.inl hi)
    · intro hx
      refine ⟨hx.1,?_⟩
      intro hk
      rcases hk with hi|ho
      · exact hx.2 hi
      · exact ho.2 hx.1
  have hMissing : μ.real (B \ K) / ν = δ := by
    rw [hrem,measureReal_sdiff hIB hBi hBfin,hVi]
    field_simp [hν.ne']
    ring
  let C := (d/(d+2))*ν*r^2
  let Q (S : Set E) := ∫ x : E in S, dist x a ^ 2 ∂μ
  have hQScale (s : ℝ) (hs : 0 ≤ s) : Q (closedBall a (r*s^p)) = C*s^k := by
    change (∫ x : E in closedBall a (r*s^p), dist x a ^ 2) = C*s^k
    rw [integral_dist_sq_closedBall a _ (mul_nonneg hr.le (Real.rpow_nonneg hs _)) hd,
      hscale s hs, mul_pow]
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
  have hQB : Q B = C := integral_dist_sq_closedBall a r hr.le hd
  have hQBi : Q Bi = C*(1-δ)^k := hQScale _ hin
  have hQBo : Q Bo = C*(1+δ)^k := hQScale _ hout
  have hfBo := integrableOn_dist_sq_of_subset_closedBall Bo hBo a ro (Subset.rfl) hBofin
  have hfBi := integrableOn_dist_sq_of_subset_closedBall Bi hBi a ri (Subset.rfl) hBifin
  have hQO : Q O = Q Bo - Q B := setIntegral_sdiff hB hfBo hBO
  have hQK : Q K = Q Bi + Q O := setIntegral_union hDis hO hfBi (hfBo.mono_set sdiff_subset)
  have hGapRaw : Q K - Q B = C*twoShellProfile d δ := by
    rw [hQK,hQO,hQB,hQBi,hQBo]
    unfold twoShellProfile
    change C*(1-δ)^k+(C*(1+δ)^k-C)-C = C*((1+δ)^k+(1-δ)^k-2)
    ring
  refine ⟨K,hK,isBounded_closedBall.subset hKsub,hvol,hMissing,?_⟩
  rw [haarUniform_dist_sq_eq_raw,haarUniform_dist_sq_eq_raw]
  change (μ.real K)⁻¹ * Q K - ν⁻¹*Q B = d/(d+2)*r^2*twoShellProfile d δ
  rw [hVK,← mul_sub,hGapRaw]
  dsimp [C]
  field_simp [hν.ne']

#print axioms twoShellProfile_attained_haarUniform
end ConvexDistancePolarProfileRaw
