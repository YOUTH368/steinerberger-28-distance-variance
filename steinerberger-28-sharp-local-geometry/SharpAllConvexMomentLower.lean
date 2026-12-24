/- SPDX-License-Identifier: MIT -/
import OutwardActualSharpMomentLower
import InwardCapUniformDirection
import SharpHausdorffDichotomy
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped InnerProductSpace ENNReal Topology

namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open OutwardTopGraph InwardCapMoment

/-- The exact outward candidate moment coefficient agrees with the earlier
scalar formula used to compare the inward branch. -/
theorem outward_coefficient_agrees (e:E) (hd : 2≤Module.finrank ℝ E) :
    outwardSharpMomentCoefficient e=coneMomentCandidateCoefficient e := by
  unfold outwardSharpMomentCoefficient coneMomentCandidateCoefficient outwardVolumeRatio
    transverseVolumeRatio calibratedRadius
  dsimp only
  have hcast : (Module.finrank ℝ E:ℝ)-1=((Module.finrank ℝ E-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1≤Module.finrank ℝ E by omega)]
    norm_num
  rw [hcast,Real.rpow_natCast]
  ring

theorem outward_coefficient_direction_independent (e₁ e₂:E)
    (he₁:‖e₁‖=1) (he₂:‖e₂‖=1) :
    outwardSharpMomentCoefficient e₁=outwardSharpMomentCoefficient e₂ := by
  unfold outwardSharpMomentCoefficient outwardVolumeRatio
  dsimp only
  rw [transverse_volume_independent e₁ e₂ he₁ he₂]

theorem outward_error_direction_independent (e₁ e₂:E)
    (he₁:‖e₁‖=1) (he₂:‖e₂‖=1) :
    outwardMomentErrorCoefficient e₁=outwardMomentErrorCoefficient e₂ := by
  unfold outwardMomentErrorCoefficient outwardVolumeRatio
  dsimp only
  rw [transverse_volume_independent e₁ e₂ he₁ he₂]

/-- Uniform sharp local radial-moment lower bound for ALL equal-unit-ball-volume
convex sets, with actual Hausdorff distance h of their closure and no assumed
annulus, apex, inward cut, closure, boundedness, measurability, or analytic
premise. The constant is the exact outward candidate coefficient. -/
theorem all_convex_sharp_moment_lower_uniform
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ (K:Set E) (_hcv:Convex ℝ K)
        (_hV:(volume : Measure E) (closedBall (0:E) 1)=(volume : Measure E) K),
        hausdorffDist (closure K) (closedBall (0:E) 1)=h →
        outwardSharpMomentCoefficient e₀-ε ≤
          ((∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume K)-
            (∫ x:E, ‖x‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1))) /
          h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let D := outwardSharpMomentCoefficient e₀
  let C := outwardMomentErrorCoefficient e₀
  have hIn := inward_branch_uniform_lower e₀ he₀ hd hε
  have hcomp : D<capCoefficient e₀ := by
    unfold D
    rw [outward_coefficient_agrees e₀ hd]
    have h := actual_inward_coefficient_gap e₀ hd
    have hC : 0≤capCoefficient e₀ := by unfold capCoefficient; dsimp only; positivity
    exact h.trans_le (by linarith)
  have hsmall₀ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
  have hsmall₁ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h<1/64 :=
    (eventually_lt_nhds (show (0:ℝ)<1/64 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hsmall₂ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h*C<ε := by
    have hc : Continuous (fun h:ℝ => h*C) := continuous_id.mul continuous_const
    have ht : Tendsto (fun h:ℝ => h*C) (𝓝 0) (𝓝 0) := by
      have hh := hc.continuousAt (x:=0)
      change Tendsto (fun h:ℝ => h*C) (𝓝 0) (𝓝 ((0:ℝ)*C)) at hh
      simpa only [zero_mul] using hh
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)
  filter_upwards [hIn,hsmall₀,hsmall₁,hsmall₂] with h hI hhpos hhsmall hherr
  intro K hcv hV hH
  have hh : 0<h := hhpos
  let Kc := closure K
  obtain ⟨hmap,hvol⟩ := ConvexDistancePolar.normalizedVolume_convex_closure K hcv
  have hV' : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) Kc :=
    hV.trans hvol.symm
  have hVpos : (volume : Measure E) Kc≠0 :=
    hV'.symm.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVfin : (volume : Measure E) Kc≠∞ := hV'.symm.trans_ne measure_closedBall_lt_top.ne
  have hb := ConvexDistancePolar.convex_isBounded_of_positive_finite_volume Kc
    isClosed_closure.measurableSet hcv.closure hVpos hVfin
  have hc : IsCompact Kc := isCompact_of_isClosed_isBounded isClosed_closure hb
  have hne : Kc.Nonempty := by
    by_contra! h
    exact hVpos (by rw [h,measure_empty])
  have hH' : hausdorffDist Kc (closedBall (0:E) 1)=h := hH
  obtain ⟨hin,hout,hbranches⟩ := compact_convex_hausdorff_annulus_dichotomy Kc hc
    hcv.closure hne (hH'.symm ▸ hh)
  rw [hH'] at hin hout hbranches
  rcases hbranches with ⟨e,he,hapex⟩ | ⟨e,he,hsupport⟩
  · have hOut := actual_outward_sharp_moment_lower Kc hc hcv.closure hd hV'
      e he hh hhsmall.le hin hout hapex
    rw [show ConvexDistancePolar.normalizedVolume Kc=ConvexDistancePolar.normalizedVolume K from hmap,
      outward_coefficient_direction_independent e e₀ he he₀,outward_error_direction_independent e e₀ he he₀] at hOut
    exact (show outwardSharpMomentCoefficient e₀-ε ≤
      outwardSharpMomentCoefficient e₀-h*outwardMomentErrorCoefficient e₀ from by
        dsimp [C] at hherr; linarith).trans hOut
  · have hInner := hI e he Kc hcv.closure hV' hsupport
    rw [show ConvexDistancePolar.normalizedVolume Kc=ConvexDistancePolar.normalizedVolume K from hmap] at hInner
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hh _)).2
    exact (mul_le_mul_of_nonneg_right (show outwardSharpMomentCoefficient e₀-ε ≤
      capCoefficient e₀-ε from sub_le_sub_right hcomp.le ε) (Real.rpow_nonneg hh.le _)).trans hInner

end SharpMomentGeometry
#print axioms SharpMomentGeometry.outward_coefficient_agrees
#print axioms SharpMomentGeometry.outward_coefficient_direction_independent
#print axioms SharpMomentGeometry.outward_error_direction_independent
#print axioms SharpMomentGeometry.all_convex_sharp_moment_lower_uniform
