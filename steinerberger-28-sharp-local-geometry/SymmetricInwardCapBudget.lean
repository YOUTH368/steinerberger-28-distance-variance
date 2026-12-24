/- SPDX-License-Identifier: MIT -/
import InwardCapUniformDirection
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
namespace SharpMomentGeometry
open InwardCapMoment ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Central symmetry about the origin, expressed without extra
measurability or closure assumptions on the body. -/
def originSymmetric (K:Set E) : Prop := ∀ x∈K, -x∈K

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem originSymmetric_closure (K:Set E) (hs:originSymmetric K) :
    originSymmetric (closure K) := by
  intro x hx
  have hClosed : IsClosed {x:E | -x∈closure K} := isClosed_closure.preimage continuous_neg
  have hSub : K⊆{x:E | -x∈closure K} := fun x hx=>subset_closure (hs x hx)
  exact closure_minimal hSub hClosed hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem opposite_open_caps_disjoint (e:E) {h:ℝ} (hh:h<1) :
    Disjoint (openInwardCap e h) (openInwardCap (-e) h) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h1 : 1-h<⟪e,x⟫_ℝ := hx.2
  have h2 : 1-h<⟪-e,x⟫_ℝ := hy.2
  rw [inner_neg_left] at h2
  linarith

/-- Exact additive inward-cap moment budget for a symmetric body with a
support plane at 1−h. The two genuinely disjoint missing caps both count. -/
theorem symmetric_normalized_defect_ge_two_open_caps (K:Set E) (hK:MeasurableSet K)
    (hb:Bornology.IsBounded K) (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (hsym:originSymmetric K) (e:E) {h:ℝ} (hh:h<1)
    (hsupport:∀ x∈K,⟪e,x⟫_ℝ≤1-h) :
    capNormalizedDefect e h+capNormalizedDefect (-e) h≤
      (∫ z:E,‖z‖^2 ∂normalizedVolume K)-
        (∫ z:E,‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)) := by
  let B := closedBall (0:E) 1
  let μ := volume (α:=E)
  let T := openInwardCap e h
  let U := openInwardCap (-e) h
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hiK : IntegrableOn (fun z:E=>‖z‖^2) K μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK (0:E) R hR hKfin
  have hiB : IntegrableOn (fun z:E=>‖z‖^2) B μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB (0:E) 1 Subset.rfl hBfin
  have hsupport' : ∀ x∈K,⟪-e,x⟫_ℝ≤1-h := by
    intro x hx
    have H := hsupport (-x) (hsym x hx)
    simpa only [inner_neg_right,inner_neg_left] using H
  have hmissT : T⊆B\K := by
    intro x hx
    exact ⟨hx.1,fun hk=>not_lt_of_ge (hsupport x hk) hx.2⟩
  have hmissU : U⊆B\K := by
    intro x hx
    exact ⟨hx.1,fun hk=>not_lt_of_ge (hsupport' x hk) hx.2⟩
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hI : IntegrableOn (fun z:E=>1-‖z‖^2) (B\K) μ :=
    (integrableOn_const hI0).sub (hiB.mono_set sdiff_subset)
  have hIn : ∀ᵐ z ∂μ.restrict (B\K), 0≤1-‖z‖^2 := by
    filter_upwards [ae_restrict_mem (hB.diff hK)] with z hz
    have hzN : ‖z‖≤1 := by simpa only [B,Metric.mem_closedBall,dist_zero_right] using hz.1
    have hs := pow_le_pow_left₀ (norm_nonneg _) hzN 2
    linarith
  have hOn : ∀ᵐ z ∂μ.restrict (K\B), 0≤‖z‖^2-1 := by
    filter_upwards [ae_restrict_mem (hK.diff hB)] with z hz
    have hzN : 1<‖z‖ := by simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le] using hz.2
    have hs := pow_le_pow_left₀ zero_le_one hzN.le 2
    linarith
  have hTm : MeasurableSet T := hB.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hUm : MeasurableSet U := hB.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hDis : Disjoint T U := opposite_open_caps_disjoint e hh
  have hSum : (∫ z:E in T,1-‖z‖^2 ∂μ)+(∫ z:E in U,1-‖z‖^2 ∂μ)≤
      ∫ z:E in B\K,1-‖z‖^2 ∂μ := by
    rw [←setIntegral_union hDis hUm (hI.mono_set hmissT) (hI.mono_set hmissU)]
    exact setIntegral_mono_set hI hIn (ae_of_all μ (fun _ hz=>union_subset hmissT hmissU hz))
  have hO := integral_nonneg_of_ae hOn
  rw [normalized_moment_defect_eq_weighted K hK hb hV]
  change (∫ z:E in T,1-‖z‖^2 ∂μ)/μ.real B+
      (∫ z:E in U,1-‖z‖^2 ∂μ)/μ.real B≤
    ((∫ z:E in B\K,1-‖z‖^2 ∂μ)+(∫ z:E in K\B,‖z‖^2-1 ∂μ))/μ.real B
  rw [←add_div]
  exact div_le_div_of_nonneg_right (hSum.trans (le_add_of_nonneg_right hO)) measureReal_nonneg

/-- Uniform actual doubled inward branch lower bound, with no prescribed
cut direction and no separate cap asymptotic premise. -/
theorem symmetric_inward_branch_uniform_lower (e₀:E) (he₀:‖e₀‖=1)
    (hd:2≤Module.finrank ℝ E) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
      ∀ (e:E) (_he:‖e‖=1) (K:Set E) (_hK:MeasurableSet K)
        (_hb:Bornology.IsBounded K)
        (_hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
        (_hsym:originSymmetric K), (∀ x∈K,⟪e,x⟫_ℝ≤1-h) →
        (2*capCoefficient e₀-ε)*h^(((Module.finrank ℝ E:ℝ)+3)/2)≤
          (∫ z:E,‖z‖^2 ∂normalizedVolume K)-
            (∫ z:E,‖z‖^2 ∂normalizedVolume (closedBall (0:E) 1)) := by
  have hlim := actual_inward_cap_limit e₀ he₀ hd
  have hnear := hlim.eventually (Ioi_mem_nhds (show capCoefficient e₀-ε/2<capCoefficient e₀ by linarith))
  have hsmall₀ : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
  have hsmall₁ : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), h<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear,hsmall₀,hsmall₁] with h hn hp hl
  intro e he K hK hb hV hsym hsupport
  let P := h^(((Module.finrank ℝ E:ℝ)+3)/2)
  have hp' : 0<h := hp
  have hP : 0<P := Real.rpow_pos_of_pos hp' _
  change capCoefficient e₀-ε/2<capNormalizedDefect e₀ h/P at hn
  have hL := (lt_div_iff₀ hP).1 hn
  have heNeg : ‖-e‖=1 := by simpa only [norm_neg] using he
  have hEq1 := capNormalizedDefect_direction_independent e₀ e he₀ he hp'.le hl.le hd
  have hEq2 := capNormalizedDefect_direction_independent e₀ (-e) he₀ heNeg hp'.le hl.le hd
  have hBudget := symmetric_normalized_defect_ge_two_open_caps K hK hb hV hsym e hl hsupport
  rw [←hEq1,←hEq2] at hBudget
  change (2*capCoefficient e₀-ε)*P≤_
  linarith only [hL,hBudget]

end SharpMomentGeometry
#print axioms SharpMomentGeometry.originSymmetric_closure
#print axioms SharpMomentGeometry.opposite_open_caps_disjoint
#print axioms SharpMomentGeometry.symmetric_normalized_defect_ge_two_open_caps
#print axioms SharpMomentGeometry.symmetric_inward_branch_uniform_lower
