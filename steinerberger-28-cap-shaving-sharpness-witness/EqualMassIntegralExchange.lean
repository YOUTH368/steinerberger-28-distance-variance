/- SPDX-License-Identifier: MIT -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarSharp
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The normalized restriction of any finite positive measure. -/
def uniformRestriction (μ : Measure Ω) (S : Set Ω) : Measure Ω :=
  (μ S)⁻¹ • μ.restrict S

theorem uniformRestriction_probability (μ : Measure Ω) (S : Set Ω)
    (h0 : μ S≠0) (hfin : μ S≠∞) : IsProbabilityMeasure (uniformRestriction μ S) := ⟨by
  rw [uniformRestriction,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel h0 hfin]⟩

/-- Exchange of equal finite mass: only the two unmatched pieces matter.
A common constant can be removed before estimating their discrepancy. -/
theorem setIntegral_exchange_abs_le (μ : Measure Ω) (K B : Set Ω)
    (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hV : μ K=μ B) (hfin : μ B≠∞)
    (f : Ω → ℝ) (hiK : IntegrableOn f K μ) (hiB : IntegrableOn f B μ)
    (c C : ℝ) (_hC : 0≤C)
    (hboundK : ∀ z∈K\B, |f z-c|≤C)
    (hboundB : ∀ z∈B\K, |f z-c|≤C) :
    |(∫ z in K, f z ∂μ)-(∫ z in B, f z ∂μ)|≤2*C*μ.real (B\K) := by
  have hKfin : μ K≠∞ := hV.trans_ne hfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hfin
  have hswap : μ (K\B)=μ (B\K) :=
    measure_sdiff_symm hK.nullMeasurableSet hB.nullMeasurableSet hV
      (measure_ne_top_of_subset inter_subset_left hKfin)
  have hswapR : μ.real (K\B)=μ.real (B\K) := congrArg ENNReal.toReal hswap
  have hKsplit := integral_inter_add_sdiff hB hiK
  have hBsplit := integral_inter_add_sdiff hK hiB
  rw [inter_comm B K] at hBsplit
  have hiO : IntegrableOn (fun z => f z-c) (K\B) μ :=
    (hiK.mono_set sdiff_subset).sub (integrableOn_const hO0)
  have hiI : IntegrableOn (fun z => f z-c) (B\K) μ :=
    (hiB.mono_set sdiff_subset).sub (integrableOn_const hI0)
  have hconst : (∫ _ : Ω in K\B, c ∂μ)=(∫ _ : Ω in B\K,c ∂μ) := by
    simp only [setIntegral_const,hswapR]
  have hO := integral_sub (hiK.mono_set (show K\B⊆K from sdiff_subset)) (integrableOn_const (C:=c) hO0)
  have hI := integral_sub (hiB.mono_set (show B\K⊆B from sdiff_subset)) (integrableOn_const (C:=c) hI0)
  have he : (∫ z in K, f z ∂μ)-(∫ z in B, f z ∂μ)=
      (∫ z in K\B,f z-c ∂μ)-(∫ z in B\K,f z-c ∂μ) := by
    linarith only [hKsplit,hBsplit,hO,hI,hconst]
  have hBO : |∫ z in K\B,f z-c ∂μ| ≤ C*μ.real (K\B) := by
    rw [←Real.norm_eq_abs]
    have h := norm_setIntegral_le_of_norm_le_const_ae (μ:=μ) (s:=K\B) (C:=C)
      (f:=fun z => f z-c) hO0.lt_top (by
        filter_upwards [ae_restrict_mem (hK.diff hB)] with z hz
        rw [Real.norm_eq_abs]
        exact hboundK z hz)
    exact h
  have hBI : |∫ z in B\K,f z-c ∂μ| ≤ C*μ.real (B\K) := by
    rw [←Real.norm_eq_abs]
    have h := norm_setIntegral_le_of_norm_le_const_ae (μ:=μ) (s:=B\K) (C:=C)
      (f:=fun z => f z-c) hI0.lt_top (by
        filter_upwards [ae_restrict_mem (hB.diff hK)] with z hz
        rw [Real.norm_eq_abs]
        exact hboundB z hz)
    exact h
  rw [he]
  calc
    _ ≤ |∫ z in K\B,f z-c ∂μ|+|∫ z in B\K,f z-c ∂μ| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (∫ z in K\B,f z-c ∂μ) (-(∫ z in B\K,f z-c ∂μ))
    _ ≤ C*μ.real (K\B)+C*μ.real (B\K) := add_le_add hBO hBI
    _ = _ := by rw [hswapR]; ring

theorem uniformRestriction_exchange_abs_le (μ : Measure Ω) (K B : Set Ω)
    (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hV : μ K=μ B) (hpos : μ B≠0) (hfin : μ B≠∞)
    (f : Ω → ℝ) (hiK : IntegrableOn f K μ) (hiB : IntegrableOn f B μ)
    (c C : ℝ) (hC : 0≤C)
    (hboundK : ∀ z∈K\B, |f z-c|≤C)
    (hboundB : ∀ z∈B\K, |f z-c|≤C) :
    |(∫ z, f z ∂uniformRestriction μ K)-(∫ z, f z ∂uniformRestriction μ B)|≤
      2*C*(μ.real (B\K)/μ.real B) := by
  have h := setIntegral_exchange_abs_le μ K B hK hB hV hfin f hiK hiB c C hC hboundK hboundB
  have hν : 0<μ.real B := ENNReal.toReal_pos hpos hfin
  rw [uniformRestriction,uniformRestriction,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul,hV,←mul_sub,abs_mul]
  change |(μ.real B)⁻¹| * |(∫ z in K,f z ∂μ)-(∫ z in B,f z ∂μ)|≤_
  rw [abs_of_nonneg (inv_nonneg.mpr hν.le)]
  change (μ.real B)⁻¹ * |(∫ z in K,f z ∂μ)-(∫ z in B,f z ∂μ)| ≤ _
  calc
    _ ≤ (μ.real B)⁻¹*(2*C*μ.real (B\K)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hν.le)
    _ = _ := by rw [div_eq_mul_inv]; ring
#print axioms uniformRestriction_probability
#print axioms setIntegral_exchange_abs_le
#print axioms uniformRestriction_exchange_abs_le
end ConvexDistancePolarSharp
