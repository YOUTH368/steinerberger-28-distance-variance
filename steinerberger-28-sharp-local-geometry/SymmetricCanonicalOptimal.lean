/- SPDX-License-Identifier: MIT -/
import SymmetricAllScaleOptimal
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A constant qualifies if it is a uniform asymptotic local lower bound,
with arbitrarily small additive slack, at fixed center and physical scale. -/
def isSymmetricLocalVarianceLowerCoefficient (a:E) (r κ:ℝ) : Prop :=
  ∀ ε:ℝ,0<ε → ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E,symmetricScaleAdmissible K a r →
    scaleHausdorff K a r=h → κ-ε≤scaleVarianceRatio K a r

/-- Exact characterization of all possible uniform asymptotic local
variance lower constants. This is a maximality statement, not merely
a lower bound and a plausibly extremal family. -/
theorem is_symmetric_local_variance_lower_coefficient_iff
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) (a:E) {r:ℝ} (hr:0<r) (κ:ℝ) :
    isSymmetricLocalVarianceLowerCoefficient a r κ ↔ κ≤2*sharpUnitCoefficient e := by
  let C := 2*sharpUnitCoefficient e
  obtain ⟨hLower,⟨F,hAdm,hH,hR⟩,hEnvelope⟩ := symmetric_sharp_variance_optimal_all_scales e he hd a hr
  constructor
  · intro hK
    by_contra! hn
    let ε := (κ-C)/3
    have hε : 0<ε := by unfold ε; linarith
    have hPred := hK ε hε
    have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<scaleHausdorff (F h) a r := hAdm.mono fun _ hh=>hh.2.2
    have hHp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
    have hId : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hH0 : Tendsto (fun h:ℝ=>scaleHausdorff (F h) a r) (𝓝[>] 0) (𝓝 0) := by
      have H := hH.mul hId
      have H' : Tendsto (fun h:ℝ=>scaleHausdorff (F h) a r/h*h) (𝓝[>] 0) (𝓝 0) := by simpa using H
      apply H'.congr'
      filter_upwards [hHp] with h hp
      rw [div_mul_cancel₀ _ hp.ne']
    have hH0' : Tendsto (fun h:ℝ=>scaleHausdorff (F h) a r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hH0,hPos⟩
    have hUpper := hR.eventually (Iio_mem_nhds (show C<C+ε by linarith))
    have hContr : ∀ᶠ h:ℝ in 𝓝[>] 0,False := by
      filter_upwards [hH0'.eventually hPred,hAdm,hUpper] with h hL ha hu
      have hl := hL (F h) ha.2.1 rfl
      unfold ε at hl hu
      linarith
    exact hContr.exists.choose_spec
  · intro hκ ε hε
    filter_upwards [hLower ε hε] with h hh
    intro K hK hH
    exact (sub_le_sub_right hκ ε).trans (hh K hK hH)

/-- The canonical-radius form of the symmetric lower estimate applies
to every positive finite-volume convex centrally symmetric set without
requiring that its radius be specified beforehand. -/
theorem canonical_positive_volume_symmetric_sharp_variance_lower
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) K≠0 → (volume:Measure E) K≠∞ →
      let a := ∫ x:E,x ∂normalizedVolume K
      let r := canonicalEqualVolumeRadius K
      centerSymmetric K a →
      0<r ∧ symmetricScaleAdmissible K a r ∧
      (scaleHausdorff K a r=h → 2*sharpUnitCoefficient e-ε≤scaleVarianceRatio K a r) := by
  filter_upwards [all_scale_symmetric_convex_sharp_variance_lower_uniform e he hd hε] with h hh
  intro K hcv hK0 hKfin
  dsimp only
  let a := ∫ x:E,x ∂normalizedVolume K
  let r := canonicalEqualVolumeRadius K
  intro hsym
  obtain ⟨hr,hV⟩ := canonical_equal_volume_radius_data K hK0 hKfin a (by omega)
  have hAdm : symmetricScaleAdmissible K a r := ⟨⟨hcv,hV,rfl⟩,hsym⟩
  exact ⟨hr,hAdm,hh K a r hr hAdm⟩

end SharpMomentGeometry
#print axioms SharpMomentGeometry.is_symmetric_local_variance_lower_coefficient_iff
#print axioms SharpMomentGeometry.canonical_positive_volume_symmetric_sharp_variance_lower
