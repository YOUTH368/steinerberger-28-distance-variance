/- SPDX-License-Identifier: MIT -/
import SharpVarianceLocalHausdorff
import ConvexWeightedMomentDefect
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform control of the actual radial second-moment defect by a
thin symmetric-difference annulus and equal Haar volume. -/
theorem actual_moment_defect_le_of_annulus (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K)
    (hV : (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1))
    {δ : ℝ} (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hOut : ∀ x∈K\closedBall (0:E) 1, |‖x‖-1|<δ)
    (hIn : ∀ x∈closedBall (0:E) 1\K, |‖x‖-1|<δ) :
    (∫ x : E, ‖x‖^2 ∂normalizedVolume K)-
      (∫ x : E, ‖x‖^2 ∂(unitBallProb : Measure E)) ≤ 6*δ := by
  let B := closedBall (0:E) 1
  let μ := (volume : Measure E)
  let V := μ.real B
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hb.measure_lt_top.ne
  have hVpos : 0<V := ENNReal.toReal_pos
    (measure_closedBall_pos μ 0 (by norm_num : (0:ℝ)<1)).ne' hBfin
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hIs : IntegrableOn (fun x : E => ‖x‖^2) B μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB 0 1 Subset.rfl hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hOs : IntegrableOn (fun x : E => ‖x‖^2) K μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK 0 R hR hKfin
  have hwi : IntegrableOn (fun x : E => 1-‖x‖^2) (B\K) μ :=
    (integrableOn_const (C:=(1:ℝ)) hI0).sub (hIs.mono_set sdiff_subset)
  have hwo : IntegrableOn (fun x : E => ‖x‖^2-1) (K\B) μ :=
    (hOs.mono_set sdiff_subset).sub (integrableOn_const (C:=(1:ℝ)) hO0)
  have hInside : (∫ x : E in B\K, 1-‖x‖^2 ∂μ) ≤ (3*δ)*V := by
    have hh : (∫ x : E in B\K, 1-‖x‖^2 ∂μ) ≤ ∫ _ : E in B\K, 3*δ ∂μ := by
      apply integral_mono_ae hwi (integrableOn_const (C:=3*δ) hI0)
      filter_upwards [ae_restrict_mem (hB.diff hK)] with x hx
      have hn : ‖x‖≤1 := by simpa only [dist_zero_right] using mem_closedBall.mp hx.1
      have hn' : 0≤1-‖x‖ := by linarith
      have ha : 1-‖x‖<δ := by
        have hh := hIn x hx
        rw [abs_of_nonpos (sub_nonpos.mpr hn),neg_sub] at hh
        exact hh
      have hmul := mul_le_mul ha.le (by linarith : 1+‖x‖≤2)
        (by linarith [norm_nonneg x] : 0≤1+‖x‖) hδ
      nlinarith only [hmul,hδ]
    rw [setIntegral_const,smul_eq_mul] at hh
    have hvol := measureReal_mono (μ:=μ) (s₁:=B\K) (s₂:=B) sdiff_subset hBfin
    exact hh.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hvol (by positivity))
  have hOutside : (∫ x : E in K\B, ‖x‖^2-1 ∂μ) ≤ (3*δ)*V := by
    have hh : (∫ x : E in K\B, ‖x‖^2-1 ∂μ) ≤ ∫ _ : E in K\B, 3*δ ∂μ := by
      apply integral_mono_ae hwo (integrableOn_const (C:=3*δ) hO0)
      filter_upwards [ae_restrict_mem (hK.diff hB)] with x hx
      have hn : 1<‖x‖ := by
        simpa only [dist_zero_right] using lt_of_not_ge (fun hh => hx.2 (mem_closedBall.mpr hh))
      have ha : ‖x‖-1<δ := by
        have hh := hOut x hx
        rwa [abs_of_pos (sub_pos.mpr hn)] at hh
      have hmul := mul_le_mul ha.le (by linarith : ‖x‖+1≤3)
        (by linarith [norm_nonneg x] : 0≤‖x‖+1) hδ
      nlinarith only [hmul]
    rw [setIntegral_const,smul_eq_mul] at hh
    have hvol := measureReal_mono (μ:=μ) (s₁:=K\B) (s₂:=K) sdiff_subset hKfin
    change μ.real (K\B)≤μ.real K at hvol
    have hreal : μ.real K=V := congrArg ENNReal.toReal hV
    rw [hreal] at hvol
    exact hh.trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hvol (by positivity))
  have hG := normalized_moment_defect_eq_weighted K hK hb hV.symm
  change (∫ x : E, ‖x‖^2 ∂normalizedVolume K)-
    (∫ x : E, ‖x‖^2 ∂(unitBallProb : Measure E)) =
    ((∫ x : E in B\K, 1-‖x‖^2 ∂μ)+(∫ x : E in K\B, ‖x‖^2-1 ∂μ))/V at hG
  rw [hG]
  exact (div_le_iff₀ hVpos).mpr (by linarith only [hInside,hOutside])

/-- Fully native sharp-leading-factor lower bound, expressed using the
actual boundary derivative integral I. For each arbitrarily small loss,
the factor is 2−2M_B I minus that loss, whenever actual Hausdorff
distance is sufficiently small. The numerical evaluation of I is not
asserted here. -/
theorem actual_convex_variance_local_leadingFactor
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {γ : ℝ} (hγ : 0<γ) :
    let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂(unitBallProb : Measure E)
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, IsClosed K → Convex ℝ K → Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)<δ →
      let α := normalizedVolume K
      let β := (unitBallProb : Measure E)
      let Mβ := VarianceCut.innerSpaceMean β β
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      0≤G ∧
      (VarianceCut.pairDistanceVariance α)-(VarianceCut.pairDistanceVariance β) ≥
        (2-2*Mβ*l-γ)*G := by
  dsimp only
  let β := (unitBallProb : Measure E)
  let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let Mβ := VarianceCut.innerSpaceMean β β
  have hl : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hMβ : 0≤Mβ := integral_nonneg fun _ => norm_nonneg _
  let ε := min 1 (γ/(8*(Mβ+1)))
  have hε : 0<ε := lt_min zero_lt_one (div_pos hγ (by positivity))
  have hε₁ : ε≤1 := min_le_left _ _
  have hε₂ : ε≤γ/(8*(Mβ+1)) := min_le_right _ _
  have hεLoss : 4*Mβ*ε≤γ/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<8*(Mβ+1))).mp hε₂
    nlinarith [hε.le]
  obtain ⟨δ₀,hδ₀,hLocal⟩ := actual_convex_variance_local_hausdorff_lower hd e he hε
  let δ := min δ₀ (min 1 (γ/(12*(l+2)^2)))
  have hδ : 0<δ := lt_min hδ₀ (lt_min zero_lt_one (div_pos hγ (by positivity)))
  have hδ₁ : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ≤γ/(12*(l+2)^2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro K hK hcv hb hV hc hH
  let α := normalizedVolume K
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  obtain ⟨hG,_,hGap⟩ := hLocal K hK hcv hb hV hc (hH.trans_le (min_le_left _ _))
  change 0≤G at hG
  change VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β ≥
    (2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G)*G at hGap
  have hne : K.Nonempty := by
    by_contra! hEmpty
    rw [hEmpty,measure_empty] at hV
    exact (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne' hV.symm
  obtain ⟨hOut,hIn⟩ := convex_hausdorff_symmetricDifference_annulus K hK hcv hb hne hH
  have hGup : G≤6*δ := actual_moment_defect_le_of_annulus K hK.measurableSet hb hV hδ.le hδ₁ hOut hIn
  have hLs : (l+2*ε)^2≤(l+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hLoss₂ : (l+2*ε)^2*G≤γ/2 := by
    have htmp := (le_div_iff₀ (by positivity : 0<12*(l+2)^2)).mp hδ₂
    calc
      _ ≤ (l+2)^2*(6*δ) := mul_le_mul hLs hGup hG (sq_nonneg _)
      _ ≤ _ := by linarith only [htmp]
  have hCoeff : 2-2*Mβ*l-γ ≤ 2-2*Mβ*(l+2*ε)-(l+2*ε)^2*G := by
    nlinarith only [hεLoss,hLoss₂]
  exact ⟨hG,(mul_le_mul_of_nonneg_right hCoeff hG).trans hGap⟩

#print axioms actual_moment_defect_le_of_annulus
#print axioms actual_convex_variance_local_leadingFactor
end ConvexDistancePolar
