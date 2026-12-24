/- SPDX-License-Identifier: MIT -/
import SharpRadialCostExchange
import SharpAllConvexMomentLower
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open ConvexDistancePolar OutwardTopGraph
def radialCostDefect (u : ℝ → ℝ) (K : Set E) : ℝ :=
  (∫ x : E, u ‖x‖ ∂normalizedVolume K) -
  (∫ x : E, u ‖x‖ ∂normalizedVolume (closedBall (0:E) 1))
def quadraticRadialDefect (K : Set E) : ℝ :=
  (∫ x : E, ‖x‖^2 ∂normalizedVolume K) -
  (∫ x : E, ‖x‖^2 ∂normalizedVolume (closedBall (0:E) 1))

/-- The nonlinear radial cost is uniformly linearized relative to the quadratic
moment defect over ALL convex sets close in Hausdorff distance to the equal-volume
unit ball. The closure can be used without changing the integrals. -/
theorem convex_radial_cost_comparison
    {u:ℝ→ℝ} (hu:Continuous u) {l ε:ℝ} (hder:HasDerivAt u l 1) (hε:0<ε) :
    ∃ δ:ℝ, 0<δ ∧ ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) (closedBall 0 1)=volume K →
      hausdorffDist (closure K) (closedBall 0 1)<δ →
      |radialCostDefect u K-(l/2)*quadraticRadialDefect K| ≤ ε * quadraticRadialDefect K := by
  obtain ⟨δ,hδ,hComp⟩ := radial_cost_exchange_twoSided (E:=E) u hu hε hder
  refine ⟨δ,hδ,?_⟩
  intro K hcv hV hH
  let Kc := closure K
  obtain ⟨hmap,hvol⟩ := normalizedVolume_convex_closure K hcv
  have hV' : (volume:Measure E) Kc=volume (closedBall (0:E) 1) := hvol.trans hV.symm
  have hVpos : (volume:Measure E) Kc≠0 := hV'.trans_ne (measure_closedBall_pos volume (0:E) zero_lt_one).ne'
  have hVfin : (volume:Measure E) Kc≠∞ := hV'.trans_ne measure_closedBall_lt_top.ne
  have hb := convex_isBounded_of_positive_finite_volume Kc isClosed_closure.measurableSet hcv.closure hVpos hVfin
  have hne : Kc.Nonempty := by
    by_contra! h
    exact hVpos (by rw [h,measure_empty])
  obtain ⟨hOut,hIn⟩ := convex_hausdorff_symmetricDifference_annulus Kc isClosed_closure hcv.closure hb hne hH
  have hx := hComp Kc isClosed_closure.measurableSet hb hV' hOut hIn
  change |radialCostDefect u Kc-(l/2)*quadraticRadialDefect Kc| ≤ ε*quadraticRadialDefect Kc at hx
  unfold radialCostDefect quadraticRadialDefect at hx ⊢
  rw [show normalizedVolume Kc=normalizedVolume K from hmap] at hx
  exact hx

theorem outward_sharp_moment_positive (e:E) (hd:2≤Module.finrank ℝ E) :
    0<outwardSharpMomentCoefficient e := by
  let d : ℝ := Module.finrank ℝ E
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hW : 0<(volume:Measure E).real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0:E) zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hV : 0<(volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hR : 0<calibratedRadius d := by unfold calibratedRadius; positivity
  unfold outwardSharpMomentCoefficient outwardVolumeRatio
  change 0<((volume:Measure (ℝ∙e)ᗮ).real (closedBall 0 1)/(volume:Measure E).real (closedBall 0 1))*
    (8*(calibratedRadius d)^(Module.finrank ℝ E-1)/(d^2*(d+1)*(d+3)))
  positivity

/-- For any continuous radial cost with positive derivative at the unit radius,
the same optimal moment geometry gives the sharp candidate lower coefficient. -/
theorem all_convex_sharp_radial_cost_lower_uniform (e:E) (he:‖e‖=1)
    (hd:2≤Module.finrank ℝ E) {u:ℝ→ℝ} (hu:Continuous u) {l:ℝ}
    (hder:HasDerivAt u l 1) (hl:0<l) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ K:Set E, Convex ℝ K →
      (volume:Measure E) (closedBall 0 1)=volume K →
      hausdorffDist (closure K) (closedBall 0 1)=h →
      (l/2)*outwardSharpMomentCoefficient e-ε ≤
      radialCostDefect u K/h^(((Module.finrank ℝ E:ℝ)+3)/2) := by
  let D := outwardSharpMomentCoefficient e
  have hD : 0<D := outward_sharp_moment_positive e hd
  let η := min (l/4) (ε/(l+D+1))
  have hpos : 0<η := lt_min (by positivity) (by positivity)
  have hηl : η≤l/4 := min_le_left _ _
  have hηE : η*(l+D+1)≤ε := (le_div_iff₀ (by positivity : 0<l+D+1)).mp (min_le_right _ _)
  have hηnon : 0≤l/2-η := by linarith
  obtain ⟨δ,hδ,hCmp⟩ := convex_radial_cost_comparison (E:=E) hu hder hpos
  have hLower := all_convex_sharp_moment_lower_uniform e he hd hpos
  have hSmall : ∀ᶠ h:ℝ in 𝓝[>] 0, h<δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ h:ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  filter_upwards [hLower,hSmall,hPos] with h hlow hsmall hp
  intro K hcv hV hH
  have hc := hCmp K hcv hV (hH ▸ hsmall)
  have hdif : (l/2-η)*quadraticRadialDefect K≤radialCostDefect u K := by
    have hh := (abs_le.mp hc).1
    linarith
  have hpow : 0<h^(((Module.finrank ℝ E:ℝ)+3)/2) := Real.rpow_pos_of_pos hp _
  have hpLow := mul_le_mul_of_nonneg_left (hlow K hcv hV hH) hηnon
  change (l/2-η)*(D-η)≤(l/2-η)*(quadraticRadialDefect K/h^(((Module.finrank ℝ E:ℝ)+3)/2)) at hpLow
  rw [←mul_div_assoc] at hpLow
  calc
    _ ≤ (l/2-η)*(D-η) := by
      have hh : η*(l+D+1)-(η*(l/2+D))≥0 := by nlinarith [mul_nonneg hpos.le (show 0≤l/2+1 by linarith)]
      nlinarith [sq_nonneg η]
    _ ≤ _ := hpLow.trans (div_le_div_of_nonneg_right hdif hpow.le)
end SharpMomentGeometry
#print axioms SharpMomentGeometry.convex_radial_cost_comparison
#print axioms SharpMomentGeometry.outward_sharp_moment_positive
#print axioms SharpMomentGeometry.all_convex_sharp_radial_cost_lower_uniform
