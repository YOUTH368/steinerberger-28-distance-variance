/- SPDX-License-Identifier: MIT -/
import SharpRadialCostHausdorff
import SharpRawWitnessMomentTransfer
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar OutwardTopGraph

/-- A single centered equal-volume convex witness family realizes the sharp
quadratic radial-moment coefficient; it has the prescribed height asymptotically. -/
theorem sharp_quadratic_radial_moment_witness (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) :
    let B := closedBall (0:E) 1
    ∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>quadraticRadialDefect (L h)/(hausdorffDist (L h) B)^(((Module.finrank ℝ E:ℝ)+3)/2))
        (𝓝[>] 0) (𝓝 (outwardSharpMomentCoefficient e)) := by
  obtain ⟨K,C,hC,hRaw,hLim⟩ := calibrated_ambient_raw_witness e he hd
  have hd' : 2≤(Module.finrank ℝ E:ℝ) := by exact_mod_cast hd
  have hA : 2<((Module.finrank ℝ E:ℝ)+3)/2 := by linarith
  exact actual_raw_witness_moment_transfer hd K hA hC hRaw hLim

/-- Any continuous radial test differentiable at 1 follows the quadratic
moment along the same actual geometric witness. This works for every
real derivative, and the family is independent of the test. -/
theorem radial_cost_witness_limit_of_moment_limit {u:ℝ→ℝ} (hu:Continuous u)
    {l A D:ℝ} (hder:HasDerivAt u l 1)
    (K:ℝ→Set E)
    (hK:∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (K h) ∧ Convex ℝ (K h) ∧
      Bornology.IsBounded (K h) ∧ (volume:Measure E) (K h)=volume (closedBall (0:E) 1) ∧
      0<hausdorffDist (K h) (closedBall (0:E) 1))
    (hH:Tendsto (fun h=>hausdorffDist (K h) (closedBall (0:E) 1)) (𝓝[>] 0) (𝓝 0))
    (hLim:Tendsto (fun h=>quadraticRadialDefect (K h)/(hausdorffDist (K h) (closedBall (0:E) 1))^A)
      (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun h=>radialCostDefect u (K h)/(hausdorffDist (K h) (closedBall (0:E) 1))^A)
      (𝓝[>] 0) (𝓝 ((l/2)*D)) := by
  let H (h:ℝ) := hausdorffDist (K h) (closedBall (0:E) 1)
  let G (h:ℝ) := quadraticRadialDefect (K h)/H h^A
  let F (h:ℝ) := radialCostDefect u (K h)/H h^A
  have hBound : ∀ᶠ h:ℝ in 𝓝[>] 0, G h ≤ |D|+1 := by
    filter_upwards [hLim.abs.eventually (Iio_mem_nhds (show |D| < |D|+1 by linarith))] with h hh
    exact (le_abs_self (G h)).trans hh.le
  have hZero : Tendsto (fun h:ℝ => F h-(l/2)*G h) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(2*(|D|+1))
    have hη : 0<η := by unfold η; positivity
    obtain ⟨δ,hδ,hcmp⟩ := convex_radial_cost_comparison (E:=E) hu hder hη
    filter_upwards [hK,hH.eventually (Iio_mem_nhds hδ),hBound] with h hk hs hg
    have hc := hcmp (K h) hk.2.1 hk.2.2.2.1.symm (by rwa [hk.1.closure_eq])
    have hp : 0<H h^A := Real.rpow_pos_of_pos hk.2.2.2.2 _
    have hc' := div_le_div_of_nonneg_right hc hp.le
    change |radialCostDefect u (K h)-l/2*quadraticRadialDefect (K h)|/H h^A ≤
      η*quadraticRadialDefect (K h)/H h^A at hc'
    rw [← abs_of_pos hp,←abs_div,sub_div,mul_div_assoc,mul_div_assoc,abs_of_pos hp] at hc'
    change |F h-(l/2)*G h|≤η*G h at hc'
    rw [Real.dist_eq,sub_zero]
    calc
      _ ≤ η*G h := hc'
      _ ≤ η*(|D|+1) := mul_le_mul_of_nonneg_left hg hη.le
      _ < ε := by unfold η; field_simp; nlinarith [abs_nonneg D]
  have hMul : Tendsto (fun h:ℝ => (l/2)*G h) (𝓝[>] 0) (𝓝 ((l/2)*D)) :=
    hLim.const_mul (l/2)
  have hSum := hZero.add hMul
  rw [zero_add] at hSum
  apply hSum.congr'
  exact Eventually.of_forall fun h => by ring

/-- Exact optimal local radial-cost coefficient for every continuous radial
cost with positive derivative at one. One actual family realizes sharpness,
and lower bound holds for every equal-volume convex set without smoothness. -/
theorem sharp_radial_cost_optimal_local_coefficient
    (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) {u:ℝ→ℝ} (hu:Continuous u)
    {l:ℝ} (hder:HasDerivAt u l 1) (hl:0<l) :
    let d : ℝ := Module.finrank ℝ E
    let B := closedBall (0:E) 1
    let C := (l/2)*outwardSharpMomentCoefficient e
    (0<C) ∧
    (∀ ε:ℝ, 0<ε → ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) B=volume K → hausdorffDist (closure K) B=h →
      C-ε≤radialCostDefect u K/h^((d+3)/2)) ∧
    (∃ L:ℝ→Set E, (∀ᶠ h:ℝ in 𝓝[>] 0, IsClosed (L h) ∧ Convex ℝ (L h) ∧
      Bornology.IsBounded (L h) ∧ (volume:Measure E) (L h)=volume B ∧
      (∫ x:E,x ∂normalizedVolume (L h))=0 ∧ 0<hausdorffDist (L h) B) ∧
      Tendsto (fun h=>hausdorffDist (L h) B/h) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun h=>radialCostDefect u (L h)/(hausdorffDist (L h) B)^((d+3)/2))
        (𝓝[>] 0) (𝓝 C)) := by
  dsimp only
  refine ⟨mul_pos (by positivity) (outward_sharp_moment_positive e hd),?_,?_⟩
  · intro ε hε
    exact all_convex_sharp_radial_cost_lower_uniform e he hd hu hder hl hε
  · obtain ⟨L,hL,hRatio,hMom⟩ := sharp_quadratic_radial_moment_witness e he hd
    have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h := self_mem_nhdsWithin
    have hId : Tendsto (fun h:ℝ=>h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hH : Tendsto (fun h=>hausdorffDist (L h) (closedBall (0:E) 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := hRatio.mul hId
      rw [mul_zero] at ht
      apply ht.congr'
      filter_upwards [hPos] with h hp
      exact div_mul_cancel₀ _ hp.ne'
    exact ⟨L,hL,hRatio,radial_cost_witness_limit_of_moment_limit hu hder L (hL.mono fun _ hx=>
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2⟩) hH hMom⟩
end SharpMomentGeometry
#print axioms SharpMomentGeometry.sharp_quadratic_radial_moment_witness
#print axioms SharpMomentGeometry.radial_cost_witness_limit_of_moment_limit
#print axioms SharpMomentGeometry.sharp_radial_cost_optimal_local_coefficient
