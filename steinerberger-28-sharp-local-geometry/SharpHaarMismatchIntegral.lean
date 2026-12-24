/- SPDX-License-Identifier: MIT -/
import SharpVariancePotentialExchange
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bounded integrand changes under equal-volume Haar normalization
by at most its oscillation times the one-sided mismatch mass fraction.
Only bounds on the two unmatched regions are needed. -/
theorem normalizedVolume_mismatch_integral_abs_le
    (K B : Set E) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hV : (volume : Measure E) K=(volume : Measure E) B)
    (hV₀ : (volume : Measure E) K≠0) (hVfin : (volume : Measure E) K≠∞)
    (f : E→ℝ) (a b : ℝ)
    (hiK : Integrable f (normalizedVolume K)) (hiB : Integrable f (normalizedVolume B))
    (hKBound : ∀ x∈K\B, a≤f x ∧ f x≤b)
    (hBBound : ∀ x∈B\K, a≤f x ∧ f x≤b) :
    |(∫ x, f x ∂normalizedVolume K)-(∫ x, f x ∂normalizedVolume B)| ≤
      (b-a)*((volume : Measure E).real (K\B)/(volume : Measure E).real B) := by
  let μ := (volume : Measure E)
  let V := μ.real B
  let m := μ.real (K\B)
  have hBvol : μ B≠0 := hV.symm.trans_ne hV₀
  have hBfin : μ B≠∞ := hV.symm.trans_ne hVfin
  have hVpos : 0<V := ENNReal.toReal_pos hBvol hBfin
  have hSwap : μ (K\B)=μ (B\K) :=
    measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hV
      (measure_ne_top_of_subset inter_subset_left hVfin)
  have hmB : μ.real (B\K)=m := congrArg ENNReal.toReal hSwap.symm
  have hmK : μ.real (K\B)=m := rfl
  have hKraw := normalizedVolume_integrableOn_of_integrable K hV₀ hVfin f hiK
  have hBraw := normalizedVolume_integrableOn_of_integrable B hBvol hBfin f hiB
  have hAK := hKraw.mono_set (show K\B⊆K from sdiff_subset)
  have hDB := hBraw.mono_set (show B\K⊆B from sdiff_subset)
  have hAfin : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hVfin
  have hDfin : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hAl : a*m≤∫ x in K\B,f x ∂μ := by
    have hh : (∫ _ : E in K\B,a ∂μ)≤∫ x in K\B,f x ∂μ := by
      apply integral_mono_ae (integrableOn_const (C:=a) hAfin) hAK
      filter_upwards [ae_restrict_mem (hK.diff hB)] with x hx
      exact (hKBound x hx).1
    rw [setIntegral_const,smul_eq_mul,hmK,mul_comm] at hh
    exact hh
  have hAu : (∫ x in K\B,f x ∂μ)≤b*m := by
    have hh : (∫ x in K\B,f x ∂μ)≤∫ _ : E in K\B,b ∂μ := by
      apply integral_mono_ae hAK (integrableOn_const (C:=b) hAfin)
      filter_upwards [ae_restrict_mem (hK.diff hB)] with x hx
      exact (hKBound x hx).2
    rw [setIntegral_const,smul_eq_mul,hmK,mul_comm] at hh
    exact hh
  have hDl : a*m≤∫ x in B\K,f x ∂μ := by
    have hh : (∫ _ : E in B\K,a ∂μ)≤∫ x in B\K,f x ∂μ := by
      apply integral_mono_ae (integrableOn_const (C:=a) hDfin) hDB
      filter_upwards [ae_restrict_mem (hB.diff hK)] with x hx
      exact (hBBound x hx).1
    rw [setIntegral_const,smul_eq_mul,hmB,mul_comm] at hh
    exact hh
  have hDu : (∫ x in B\K,f x ∂μ)≤b*m := by
    have hh : (∫ x in B\K,f x ∂μ)≤∫ _ : E in B\K,b ∂μ := by
      apply integral_mono_ae hDB (integrableOn_const (C:=b) hDfin)
      filter_upwards [ae_restrict_mem (hB.diff hK)] with x hx
      exact (hBBound x hx).2
    rw [setIntegral_const,smul_eq_mul,hmB,mul_comm] at hh
    exact hh
  have hKS := integral_inter_add_sdiff hB hKraw
  have hBS := integral_inter_add_sdiff hK hBraw
  rw [inter_comm B K] at hBS
  have hraw : |(∫ x in K,f x ∂μ)-(∫ x in B,f x ∂μ)| ≤ (b-a)*m := by
    apply abs_le.mpr
    constructor <;> linarith only [hAl,hAu,hDl,hDu,hKS,hBS]
  have hVreal : μ.real K=V := congrArg ENNReal.toReal hV
  rw [integral_normalizedVolume_real,integral_normalizedVolume_real]
  change |(μ.real K)⁻¹*(∫ x in K,f x ∂μ)-V⁻¹*(∫ x in B,f x ∂μ)|≤(b-a)*(m/V)
  rw [hVreal,←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hVpos.le)]
  calc
    _ ≤ V⁻¹*((b-a)*m) := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hVpos.le)
    _ = _ := by ring

/-- The actual normalized distance potential difference is bounded by
twice the common support radius times the one-sided mismatch fraction. -/
theorem normalizedVolume_potential_mismatch_bound
    (K B : Set E) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hbK : Bornology.IsBounded K) (hbB : Bornology.IsBounded B)
    (hV : (volume : Measure E) K=(volume : Measure E) B)
    (hV₀ : (volume : Measure E) K≠0)
    (R : ℝ) (hRK : ∀ x∈K, ‖x‖≤R) (hRB : ∀ x∈B, ‖x‖≤R)
    (x : E) (hx : ‖x‖≤R) :
    |VarianceCut.distancePotential (normalizedVolume K) x-
      VarianceCut.distancePotential (normalizedVolume B) x| ≤
      2*R*((volume : Measure E).real (K\B)/(volume : Measure E).real B) := by
  have hBvol : (volume : Measure E) B≠0 := hV.symm.trans_ne hV₀
  let α := normalizedVolume K
  let β := normalizedVolume B
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hV₀ hbK.measure_lt_top.ne
  let _ : IsProbabilityMeasure β := normalizedVolume_probability B hBvol hbB.measure_lt_top.ne
  have hα₁ := (normalizedVolume_bounded_norm_moments K hK hbK hV₀).1
  have hβ₁ := (normalizedVolume_bounded_norm_moments B hB hbB hBvol).1
  have hA := VarianceCut.integrable_potential_slice α x hα₁
  have hB' := VarianceCut.integrable_potential_slice β x hβ₁
  have hKBound (y : E) (hy : y∈K\B) : 0≤‖x-y‖ ∧ ‖x-y‖≤2*R := by
    refine ⟨norm_nonneg _,(norm_sub_le _ _).trans ?_⟩
    linarith [hRK y hy.1]
  have hBBound (y : E) (hy : y∈B\K) : 0≤‖x-y‖ ∧ ‖x-y‖≤2*R := by
    refine ⟨norm_nonneg _,(norm_sub_le _ _).trans ?_⟩
    linarith [hRB y hy.1]
  have hh := normalizedVolume_mismatch_integral_abs_le K B hK hB hV hV₀ hbK.measure_lt_top.ne
    (fun y : E => ‖x-y‖) 0 (2*R) hA hB' hKBound hBBound
  simpa only [sub_zero,VarianceCut.distancePotential] using hh

omit [BorelSpace E] in
/-- Symmetry of the actual pair-distance mean under exchanging the two laws. -/
theorem pairDistanceMean_symm_for_normalizedVolume
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    VarianceCut.innerSpaceMean α β=VarianceCut.innerSpaceMean β α := by
  unfold VarianceCut.innerSpaceMean
  have h := integral_prod_swap (μ:=α) (ν:=β) (fun p : E×E => ‖p.1-p.2‖)
  simp only [Prod.fst_swap,Prod.snd_swap,norm_sub_rev] at h
  exact h.symm

/-- The actual signed energy difference is of quadratic order in the
relative one-sided mismatch mass. No signed-measure implementation
or smooth boundary assumption is required. -/
theorem normalizedVolume_pairMean_energy_bound
    (K B : Set E) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hbK : Bornology.IsBounded K) (hbB : Bornology.IsBounded B)
    (hV : (volume : Measure E) K=(volume : Measure E) B)
    (hV₀ : (volume : Measure E) K≠0)
    (R : ℝ) (hRK : ∀ x∈K, ‖x‖≤R) (hRB : ∀ x∈B, ‖x‖≤R) :
    let α := normalizedVolume K
    let β := normalizedVolume B
    let Δ := (volume : Measure E).real (K\B)/(volume : Measure E).real B
    |VarianceCut.innerSpaceMean α α+VarianceCut.innerSpaceMean β β-
      2*VarianceCut.innerSpaceMean α β| ≤ 4*R*Δ^2 := by
  dsimp only
  let α := normalizedVolume K
  let β := normalizedVolume B
  let Δ := (volume : Measure E).real (K\B)/(volume : Measure E).real B
  let Pα := VarianceCut.distancePotential α
  let Pβ := VarianceCut.distancePotential β
  let f := fun x : E => Pα x-Pβ x
  have hBvol : (volume : Measure E) B≠0 := hV.symm.trans_ne hV₀
  let _ : IsProbabilityMeasure α := normalizedVolume_probability K hV₀ hbK.measure_lt_top.ne
  let _ : IsProbabilityMeasure β := normalizedVolume_probability B hBvol hbB.measure_lt_top.ne
  have hα₁ := (normalizedVolume_bounded_norm_moments K hK hbK hV₀).1
  have hβ₁ := (normalizedVolume_bounded_norm_moments B hB hbB hBvol).1
  have hAA : Integrable Pα α := VarianceCut.integrable_distancePotential α α hα₁ hα₁
  have hAB : Integrable Pβ α := VarianceCut.integrable_distancePotential α β hα₁ hβ₁
  have hBA : Integrable Pα β := VarianceCut.integrable_distancePotential β α hβ₁ hα₁
  have hBB : Integrable Pβ β := VarianceCut.integrable_distancePotential β β hβ₁ hβ₁
  have hfA : Integrable f α := hAA.sub hAB
  have hfB : Integrable f β := hBA.sub hBB
  have hfb (x : E) (hx : ‖x‖≤R) : -(2*R*Δ)≤f x ∧ f x≤2*R*Δ := by
    have hh := normalizedVolume_potential_mismatch_bound K B hK hB hbK hbB hV hV₀ R hRK hRB x hx
    exact abs_le.mp hh
  have hE := normalizedVolume_mismatch_integral_abs_le K B hK hB hV hV₀
    hbK.measure_lt_top.ne f (-(2*R*Δ)) (2*R*Δ) hfA hfB
    (fun x hx => hfb x (hRK x hx.1)) (fun x hx => hfb x (hRB x hx.1))
  change |(∫ x, Pα x-Pβ x ∂α)-(∫ x, Pα x-Pβ x ∂β)| ≤
    (2*R*Δ- -(2*R*Δ))*Δ at hE
  rw [integral_sub hAA hAB,integral_sub hBA hBB] at hE
  unfold Pα Pβ at hE
  rw [VarianceCut.potential_integral α α hα₁ hα₁,
    VarianceCut.potential_integral α β hα₁ hβ₁,
    VarianceCut.potential_integral β α hβ₁ hα₁,
    VarianceCut.potential_integral β β hβ₁ hβ₁,
    ← pairDistanceMean_symm_for_normalizedVolume α β] at hE
  convert hE using 1
  · congr 1; ring
  · ring

#print axioms normalizedVolume_mismatch_integral_abs_le
#print axioms normalizedVolume_potential_mismatch_bound
#print axioms normalizedVolume_pairMean_energy_bound
end ConvexDistancePolar
