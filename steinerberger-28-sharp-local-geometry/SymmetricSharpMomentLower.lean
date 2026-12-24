/- SPDX-License-Identifier: MIT -/
import SymmetricInwardCapBudget
import SharpAllConvexMomentLower
import OutwardDisjointPatchBudget
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped InnerProductSpace ENNReal Topology
namespace SharpMomentGeometry
open OutwardTopGraph InwardCapMoment ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The two actual calibrated outward patches of a symmetric body both
count, yielding the doubled leading lower coefficient with explicit error. -/
theorem symmetric_outward_moment_lower
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K) (hsym:originSymmetric K)
    (hd:2≤Module.finrank ℝ E)
    (hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
    (e:E) (he:‖e‖=1) {h:ℝ} (hh:0<h) (hhsmall:h≤1/64)
    (hinner:closedBall (0:E) (1-h)⊆K) (houter:K⊆closedBall (0:E) (1+h))
    (hapex:(1+h)•e∈K) :
    2*outwardSharpMomentCoefficient e-2*h*outwardMomentErrorCoefficient e≤
      ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-(∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
        h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  have heNeg : ‖-e‖=1 := by simpa only [norm_neg] using he
  have hapNeg : (1+h)•(-e)∈K := by
    rw [smul_neg]
    exact hsym _ hapex
  have hSep : 8*Real.sqrt h<‖e-(-e)‖ := by
    rw [sub_neg_eq_add,←two_smul ℝ e,norm_smul,Real.norm_eq_abs,he,mul_one]
    have H : |(2:ℝ)|=2 := by norm_num
    rw [H]
    have hsq := Real.sq_sqrt hh.le
    nlinarith [Real.sqrt_nonneg h]
  have hE := actual_local_patch_moment_lower K hc hcv hd e he hh hhsmall hinner houter hapex
  have hN := actual_local_patch_moment_lower K hc hcv hd (-e) heNeg hh hhsmall hinner houter hapNeg
  rw [outward_coefficient_direction_independent (-e) e heNeg he,
    outward_error_direction_independent (-e) e heNeg he] at hN
  have hB := local_patch_pair_budget K hc hV e (-e) hh hSep
  linarith only [hE,hN,hB]

/-- Uniform sharp candidate lower bound in the genuine centrally symmetric
convex equal-volume class (closure is allowed, no radial or smoothness premise). -/
theorem symmetric_convex_sharp_moment_lower_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
      ∀ (K:Set E) (_hcv:Convex ℝ K)
        (_hV:(volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) K)
        (_hsym:originSymmetric K),
        hausdorffDist (closure K) (closedBall (0:E) 1)=h →
        2*outwardSharpMomentCoefficient e₀-ε≤
          ((∫ x:E,‖x‖^2 ∂normalizedVolume K)-
            (∫ x:E,‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1)))/
          h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let D := outwardSharpMomentCoefficient e₀
  let C := outwardMomentErrorCoefficient e₀
  have hIn := symmetric_inward_branch_uniform_lower e₀ he₀ hd hε
  have hcomp : D<capCoefficient e₀ := by
    unfold D
    rw [outward_coefficient_agrees e₀ hd]
    have h := actual_inward_coefficient_gap e₀ hd
    have hC : 0≤capCoefficient e₀ := by unfold capCoefficient; dsimp only; positivity
    exact h.trans_le (by linarith)
  have hsmall₀ : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
  have hsmall₁ : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), h<1/64 :=
    (eventually_lt_nhds (show (0:ℝ)<1/64 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hsmall₂ : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ), 2*h*C<ε := by
    have hc : Continuous (fun h:ℝ=>2*h*C) := (continuous_const.mul continuous_id).mul continuous_const
    have ht : Tendsto (fun h:ℝ=>2*h*C) (𝓝 0) (𝓝 0) := by
      have H := hc.continuousAt (x:=0)
      change Tendsto (fun h:ℝ=>2*h*C) (𝓝 0) (𝓝 (2*0*C)) at H
      simpa only [mul_zero,zero_mul] using H
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)
  filter_upwards [hIn,hsmall₀,hsmall₁,hsmall₂] with h hI hhpos hhsmall hherr
  intro K hcv hV hsym hH
  have hh : 0<h := hhpos
  let Kc := closure K
  obtain ⟨hmap,hvol⟩ := normalizedVolume_convex_closure K hcv
  have hV' : (volume:Measure E) (closedBall (0:E) 1)=(volume:Measure E) Kc :=
    hV.trans hvol.symm
  have hVpos : (volume:Measure E) Kc≠0 :=
    hV'.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVfin : (volume:Measure E) Kc≠∞ := hV'.symm.trans_ne measure_closedBall_lt_top.ne
  have hb := convex_isBounded_of_positive_finite_volume Kc isClosed_closure.measurableSet hcv.closure hVpos hVfin
  have hc : IsCompact Kc := isCompact_of_isClosed_isBounded isClosed_closure hb
  have hne : Kc.Nonempty := by
    by_contra! hn
    exact hVpos (by rw [hn,measure_empty])
  have hsymc : originSymmetric Kc := originSymmetric_closure K hsym
  have hH' : hausdorffDist Kc (closedBall (0:E) 1)=h := hH
  obtain ⟨hin,hout,hbranches⟩ := compact_convex_hausdorff_annulus_dichotomy Kc hc hcv.closure hne (hH'.symm ▸ hh)
  rw [hH'] at hin hout hbranches
  rcases hbranches with ⟨e,he,hapex⟩|⟨e,he,hsupport⟩
  · have hOut := symmetric_outward_moment_lower Kc hc hcv.closure hsymc hd hV'
      e he hh hhsmall.le hin hout hapex
    rw [show normalizedVolume Kc=normalizedVolume K from hmap,
      outward_coefficient_direction_independent e e₀ he he₀,
      outward_error_direction_independent e e₀ he he₀] at hOut
    have hL : 2*D-ε≤2*D-2*h*C := by linarith
    exact hL.trans hOut
  · have hInner := hI e he Kc isClosed_closure.measurableSet hb hV' hsymc hsupport
    rw [show normalizedVolume Kc=normalizedVolume K from hmap] at hInner
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hh _)).2
    have hL : 2*D-ε≤2*capCoefficient e₀-ε := by linarith
    exact (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hh.le _)).trans hInner

end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_outward_moment_lower
#print axioms SharpMomentGeometry.symmetric_convex_sharp_moment_lower_uniform
