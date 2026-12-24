/- SPDX-License-Identifier: MIT -/
import SharpVarianceTwoSidedNative
import SharpVarianceWitnessLimitScalar
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Native two-sided variance witness transfer. For actual equal-volume
centered convex near-ball competitors, a radial second-moment coefficient
at scale H^A (A>2) and mismatch O(H^(A-1)) imply the actual pair-distance
variance coefficient (2−2 M_B I) times the radial one. The derivative I
is the true boundary potential derivative integral, not a hypothesis.
This theorem transfers a witness coefficient, but does not construct
the geometric witness or compute I numerically. -/
theorem actual_convex_variance_witness_limit
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {ι : Type*} {f : Filter ι} (K : ι→Set E)
    {A C R D : ℝ} (hA : 2<A) (hC : 0≤C) (hR : 1≤R) :
    let B := closedBall (0:E) 1
    let β := (unitBallProb : Measure E)
    let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
    let M := VarianceCut.innerSpaceMean β β
    let α (i : ι) := normalizedVolume (K i)
    let H (i : ι) := hausdorffDist (K i) B
    let G (i : ι) := (∫ x : E, ‖x‖^2 ∂α i)-(∫ x : E, ‖x‖^2 ∂β)
    let Δ (i : ι) := (volume : Measure E).real (K i\B)/(volume : Measure E).real B
    let W (i : ι) := VarianceCut.pairDistanceVariance (α i)-VarianceCut.pairDistanceVariance β
    Tendsto H f (𝓝 0) →
    (∀ᶠ i in f, IsClosed (K i) ∧ Convex ℝ (K i) ∧ Bornology.IsBounded (K i) ∧
      (volume : Measure E) (K i)=(volume : Measure E) B ∧
      (∫ x : E, x ∂α i)=0 ∧ (∀ x∈K i, ‖x‖≤R) ∧
      0<H i ∧ 0≤G i ∧ G i≤C*(H i)^A ∧ |Δ i|≤C*(H i)^(A-1)) →
    Tendsto (fun i => G i/(H i)^A) f (𝓝 D) →
    Tendsto (fun i => W i/(H i)^A) f (𝓝 ((2-2*M*l)*D)) := by
  dsimp only
  let B := closedBall (0:E) 1
  let β := (unitBallProb : Measure E)
  let l := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let M := VarianceCut.innerSpaceMean β β
  let α (i : ι) := normalizedVolume (K i)
  let H (i : ι) := hausdorffDist (K i) B
  let G (i : ι) := (∫ x : E, ‖x‖^2 ∂α i)-(∫ x : E, ‖x‖^2 ∂β)
  let Δ (i : ι) := (volume : Measure E).real (K i\B)/(volume : Measure E).real B
  let W (i : ι) := VarianceCut.pairDistanceVariance (α i)-VarianceCut.pairDistanceVariance β
  change Tendsto H f (𝓝 0) →
    (∀ᶠ i in f, IsClosed (K i) ∧ Convex ℝ (K i) ∧ Bornology.IsBounded (K i) ∧
      (volume : Measure E) (K i)=(volume : Measure E) B ∧
      (∫ x : E, x ∂α i)=0 ∧ (∀ x∈K i, ‖x‖≤R) ∧
      0<H i ∧ 0≤G i ∧ G i≤C*(H i)^A ∧ |Δ i|≤C*(H i)^(A-1)) →
    Tendsto (fun i => G i/(H i)^A) f (𝓝 D) →
    Tendsto (fun i => W i/(H i)^A) f (𝓝 ((2-2*M*l)*D))
  intro hH hBounds hRaw
  have hM₀ : 0≤M := integral_nonneg fun _ => norm_nonneg _
  have hl₀ : 0≤l := actual_unitBall_radial_derivative_nonneg e he
  have hScalarBounds : ∀ᶠ i in f, 0<H i ∧ 0≤G i ∧ G i≤C*(H i)^A ∧
      |Δ i|≤C*(H i)^(A-1) := by
    filter_upwards [hBounds] with i hi
    rcases hi with ⟨_,_,_,_,_,_,hh,hG₀,hG,hΔ⟩
    exact ⟨hh,hG₀,hG,hΔ⟩
  have hErr : ∀ ε : ℝ, 0<ε → ∀ᶠ i in f,
      |W i-(2-2*M*l)*G i|≤
        2*M*(2*ε*G i+4*R*(Δ i)^2)+(l*G i+(2*ε*G i+4*R*(Δ i)^2))^2 := by
    intro ε hε
    obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_twoSided_error hd e he hε hR
    have hh := (tendsto_order.1 hH).2 δ hδ
    filter_upwards [hBounds,hh] with i hi hhi
    rcases hi with ⟨hc,hcv,hb,hV,hcenter,hRK,_,_,_,_⟩
    exact (hLocal (K i) hc hcv hb hV hcenter hhi hRK).2.2
  exact SharpVarianceLocal.variance_scaled_limit_from_moment hA hC hM₀ hl₀
    (by linarith) hH hScalarBounds hErr hRaw

#print axioms actual_convex_variance_witness_limit
end ConvexDistancePolar
