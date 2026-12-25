/- SPDX-License-Identifier: MIT -/
import CalibratedNegativeRadiusContinuity
import NegativeProjectedExactSandwichActual
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OutwardTopGraph

/-- Strict ordering of the calibrated inner and outer endpoints as the
fixed negative threshold is increased strictly below its depth. -/
theorem negative_radii_strictly_nested {T τ₁ τ₂:ℝ}
    (h12:τ₁<τ₂) (h2:τ₂<calibratedNegativeDepth T) :
    calibratedNegativeInnerRadius T τ₁<calibratedNegativeInnerRadius T τ₂ ∧
    calibratedNegativeOuterRadius T τ₂<calibratedNegativeOuterRadius T τ₁ := by
  let c := (1+T^2/2)/T
  have hD : τ₂<c^2/2-1 := h2
  have hh : 0≤c^2-2*(1+τ₂) := by linarith
  have hstrict : c^2-2*(1+τ₂)<c^2-2*(1+τ₁) := by linarith
  have hSqrt := Real.sqrt_lt_sqrt hh hstrict
  change c-Real.sqrt (c^2-2*(1+τ₁))<c-Real.sqrt (c^2-2*(1+τ₂)) ∧
    c+Real.sqrt (c^2-2*(1+τ₂))<c+Real.sqrt (c^2-2*(1+τ₁))
  exact ⟨by linarith, by linarith⟩

/-- At a fixed positive level margin, the two exactly rescaled annuli
eventually also contain the unscaled target annulus between them. -/
theorem eventual_rescaled_negative_endpoints_nested
    {ι:Type*} {l:Filter ι} (H:ι→ℝ) (hH:Tendsto H l (𝓝 0))
    {T τ η:ℝ} (hη:0<η) (hτhi:τ+η<calibratedNegativeDepth T) :
    let a := calibratedNegativeInnerRadius T
    let b := calibratedNegativeOuterRadius T
    ∀ᶠ i in l, let s:=1-τ*H i
      a (τ-η)/s≤a τ ∧ a τ≤a (τ+η)/s ∧
      b (τ+η)/s≤b τ ∧ b τ≤b (τ-η)/s := by
  dsimp only
  let a := calibratedNegativeInnerRadius T
  let b := calibratedNegativeOuterRadius T
  let s := fun i=>1-τ*H i
  have hs : Tendsto s l (𝓝 1) := by
    unfold s
    simpa using (tendsto_const_nhds.sub (hH.const_mul τ))
  have hLo := negative_radii_strictly_nested (show τ-η<τ by linarith) (show τ<calibratedNegativeDepth T by linarith)
  have hHi := negative_radii_strictly_nested (show τ<τ+η by linarith) hτhi
  change a (τ-η)<a τ ∧ b τ<b (τ-η) at hLo
  change a τ<a (τ+η) ∧ b (τ+η)<b τ at hHi
  have hlim (x:ℝ) : Tendsto (fun i=>x/s i) l (𝓝 x) := by
    have Hx := (tendsto_const_nhds (x:=x)).div hs one_ne_zero
    rw [div_one] at Hx
    convert Hx using 1
    funext i
    rfl
  have haLo := (hlim (a (τ-η))).eventually (Iio_mem_nhds hLo.1)
  have haHi := (hlim (a (τ+η))).eventually (Ioi_mem_nhds hHi.1)
  have hbLo := (hlim (b (τ-η))).eventually (Ioi_mem_nhds hLo.2)
  have hbHi := (hlim (b (τ+η))).eventually (Iio_mem_nhds hHi.2)
  filter_upwards [haLo,haHi,hbLo,hbHi] with i haL haH hbL hbH
  exact ⟨haL.le,haH.le,hbH.le,hbL.le⟩

theorem radial_annulus_subset_of_endpoints {F:Type*} [Norm F]
    {a b A B:ℝ} (ha:A≤a) (hb:b≤B) :
    (radialAnnulus a b : Set F)⊆radialAnnulus A B := by
  intro x hx
  exact ⟨ha.trans hx.1,hx.2.trans hb⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.negative_radii_strictly_nested
#print axioms OutwardTopGraph.eventual_rescaled_negative_endpoints_nested
#print axioms OutwardTopGraph.radial_annulus_subset_of_endpoints
