/- SPDX-License-Identifier: MIT -/
import SharpBoundaryMeanIdentity
import SharpVarianceWitnessLimitNative
import SharpVarianceLocalLeadingFactor
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The explicit local radial-moment-to-variance conversion factor is
positive in every dimension at least two, with a simple analytic bound. -/
theorem actual_variance_conversion_factor_exact_positive
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1) :
    let d : ℝ := Module.finrank ℝ E
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let I := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    2-2*M*I=k ∧ (d-1)/(d*(d+2))≤k ∧ 0<k := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let I := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  have hd' : 2≤d := by
    change 2≤(Module.finrank ℝ E:ℝ)
    exact_mod_cast hd
  have hdR : 0<d := by linarith
  have hI := actual_boundary_derivative_eq_pairMean hd e he
  change I=((d+1)*(2*d+1)/(4*d^2))*M at hI
  have hEq : 2-2*M*I=k := by
    rw [hI]
    unfold k
    field_simp
  let B := closedBall (0:E) 1
  have hβeq : normalizedVolume B=β := rfl
  have hBvol : (volume : Measure E) B≠0 :=
    (measure_closedBall_pos (volume : Measure E) 0 (by norm_num : (0:ℝ)<1)).ne'
  obtain ⟨hβ₁,hβ₂⟩ : Integrable (fun x : E => ‖x‖) β ∧ Integrable (fun x : E => ‖x‖^2) β := by
    rw [←hβeq]
    exact normalizedVolume_bounded_norm_moments B isClosed_closedBall.measurableSet isBounded_closedBall hBvol
  have hV : 0≤VarianceCut.pairDistanceVariance β :=
    haarPairDistanceVariance_closedBall_nonneg (0:E) 1 (by norm_num)
  have hPair := VarianceCut.centered_pair_square β hβ₁ hβ₂ unitBallProb_centroid_zero
  have hNorm := actual_unitBall_radial_power_moment (by omega : 0<Module.finrank ℝ E) 2
  change (∫ x : E,‖x‖^2 ∂β)=d/(d+2) at hNorm
  change 0≤(∫ p : E×E, ‖p.1-p.2‖^2 ∂β.prod β)-M^2 at hV
  rw [hPair,hNorm] at hV
  have hM₂ : M^2≤2*d/(d+2) := by
    rw [mul_div_assoc]
    exact sub_nonneg.mp hV
  let c := (d+1)*(2*d+1)/(2*d^2)
  have hc : 0≤c := by unfold c; positivity
  have hMul := mul_le_mul_of_nonneg_left hM₂ hc
  have hk : (d-1)/(d*(d+2))≤k := by
    have hh : k=2-c*M^2 := by unfold k c; field_simp; ring
    rw [hh]
    calc
      _ = 2-c*(2*d/(d+2)) := by
        unfold c; field_simp; ring
      _ ≤ _ := by linarith only [hMul]
  exact ⟨hEq,hk,(div_pos (by linarith) (by positivity)).trans_le hk⟩

/-- Every sufficiently close actual equal-volume centered convex body
has the explicit sharp-leading-factor lower comparison, with arbitrary
positive loss. Numerical coefficient matches the paper's analytic factor. -/
theorem actual_convex_variance_local_explicitLeadingFactor
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {γ : ℝ} (hγ : 0<γ) :
    let d : ℝ := Module.finrank ℝ E
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
    ∃ δ : ℝ, 0<δ ∧ ∀ K : Set E, IsClosed K → Convex ℝ K → Bornology.IsBounded K →
      (volume : Measure E) K=(volume : Measure E) (closedBall (0:E) 1) →
      (∫ x : E, x ∂normalizedVolume K)=0 →
      hausdorffDist K (closedBall (0:E) 1)<δ →
      let α := normalizedVolume K
      let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
      0≤G ∧ VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β≥(k-γ)*G := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let I := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  obtain ⟨hk,_,_⟩ := actual_variance_conversion_factor_exact_positive hd e he
  change 2-2*M*I=k at hk
  obtain ⟨δ,hδ,hLocal⟩ := actual_convex_variance_local_leadingFactor hd e he hγ
  refine ⟨δ,hδ,?_⟩
  intro K hK hcv hb hV hc hH
  have hh := hLocal K hK hcv hb hV hc hH
  let α := normalizedVolume K
  let G := (∫ x : E, ‖x‖^2 ∂α)-(∫ x : E, ‖x‖^2 ∂β)
  change 0≤G ∧ VarianceCut.pairDistanceVariance α-VarianceCut.pairDistanceVariance β≥(2-2*M*I-γ)*G at hh
  rw [hk] at hh
  exact hh

/-- Native matching upper/lower conversion of a radial moment witness to
the actual variance coefficient, with the exact analytic factor. -/
theorem actual_convex_variance_witness_limit_explicitFactor
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    {ι : Type*} {f : Filter ι} (K : ι→Set E)
    {A C R D : ℝ} (hA : 2<A) (hC : 0≤C) (hR : 1≤R) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let β := (unitBallProb : Measure E)
    let M := VarianceCut.innerSpaceMean β β
    let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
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
    Tendsto (fun i => W i/(H i)^A) f (𝓝 (k*D)) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let B := closedBall (0:E) 1
  let β := (unitBallProb : Measure E)
  let M := VarianceCut.innerSpaceMean β β
  let I := ∫ y : E, ⟪e-y,e⟫/‖e-y‖ ∂β
  let k := 2*(1-(d+1)*(2*d+1)*M^2/(4*d^2))
  let α (i : ι) := normalizedVolume (K i)
  let H (i : ι) := hausdorffDist (K i) B
  let G (i : ι) := (∫ x : E, ‖x‖^2 ∂α i)-(∫ x : E, ‖x‖^2 ∂β)
  let W (i : ι) := VarianceCut.pairDistanceVariance (α i)-VarianceCut.pairDistanceVariance β
  obtain ⟨hk,_,_⟩ := actual_variance_conversion_factor_exact_positive hd e he
  change 2-2*M*I=k at hk
  intro hH hBounds hRaw
  have hh := actual_convex_variance_witness_limit hd e he K hA hC hR hH hBounds hRaw
  change Tendsto (fun i => W i/(H i)^A) f (𝓝 ((2-2*M*I)*D)) at hh
  rw [hk] at hh
  exact hh

#print axioms actual_variance_conversion_factor_exact_positive
#print axioms actual_convex_variance_local_explicitLeadingFactor
#print axioms actual_convex_variance_witness_limit_explicitFactor
end ConvexDistancePolar
