/- SPDX-License-Identifier: MIT -/
import SharpRadialCostOptimal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar OutwardTopGraph

/-- Universal sharp witness: all continuous radial costs differentiable at the
unit radius are simultaneously calibrated, with the same geometric sequence.
The derivative is allowed to be any real number for the witness statement. -/
theorem universal_convex_radial_cost_witness (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    ∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      ∀ (u:ℝ→ℝ) (l:ℝ), Continuous u → HasDerivAt u l 1 →
        Tendsto (fun h=>radialCostDefect u (L h)/(hausdorffDist (L h) B)^((d+3)/2))
          (𝓝[>] 0) (𝓝 ((l/2)*outwardSharpMomentCoefficient e)) := by
  dsimp only
  obtain ⟨L,hL,hRatio,hMom⟩ := sharp_quadratic_radial_moment_witness e he hd
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
  have hId : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hH : Tendsto (fun h=>hausdorffDist (L h) (closedBall (0:E) 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht := hRatio.mul hId
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hPos] with h hp
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨L,hL,hRatio,?_⟩
  intro u l hu hder
  exact radial_cost_witness_limit_of_moment_limit hu hder L (hL.mono fun _ hx=>
    ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2⟩) hH hMom

/-- Actual sharp local Hausdorff coefficient of each positive radial power
moment. This is an ordinary real exponent q>0, not just integer moments. -/
theorem sharp_radial_power_optimal_local_coefficient
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {q:ℝ} (hq:0<q) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let C := (q/2)*outwardSharpMomentCoefficient e
    let F (K:Set E) := (∫ x:E,‖x‖^q ∂normalizedVolume K)-
      (∫ x:E,‖x‖^q ∂normalizedVolume B)
    (0<C) ∧
    (∀ ε:ℝ, 0<ε → ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) B=volume K → hausdorffDist (closure K) B=h →
      C-ε≤F K/h^((d+3)/2)) ∧
    (∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>F (L h)/(hausdorffDist (L h) B)^((d+3)/2))
        (𝓝[>] 0) (𝓝 C)) := by
  have hder : HasDerivAt (fun x:ℝ=>x^q) q 1 := by
    simpa only [Real.one_rpow,mul_one] using Real.hasDerivAt_rpow_const (p:=q) (x:=1) (Or.inl one_ne_zero)
  exact sharp_radial_cost_optimal_local_coefficient e he hd (Real.continuous_rpow_const hq.le) hder hq
end SharpMomentGeometry
#print axioms SharpMomentGeometry.universal_convex_radial_cost_witness
#print axioms SharpMomentGeometry.sharp_radial_power_optimal_local_coefficient
