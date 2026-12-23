/- SPDX-License-Identifier: MIT -/
import ConvexHausdorffAbsolute
import ConvexAngularVarianceFullProfile
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual angular profile, together with a scale-free local Hausdorff
bound for the same centroid ball. The only analytic assumption is the
unit-ball moment comparison criterion. -/
theorem convex_variance_hausdorff_of_unitBallMoment
    (hd : 2 ≤ Module.finrank ℝ E) (hAnalytic : UnitBallMomentVarianceComparison E)
    (K : Set E) (hConv : Convex ℝ K)
    (hvol : (volume : Measure E) K ≠ 0) (hfin : (volume : Measure E) K ≠ ∞) :
    let a := ∫ x : E, x ∂normalizedVolume K
    ∃ r : ℝ, 0 < r ∧
      let B := closedBall a r
      let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
      let d : ℝ := Module.finrank ℝ E
      let H := Metric.hausdorffDist (closure K) B
      let VB := pairDistanceVariance (normalizedVolume B)
      let VK := pairDistanceVariance (normalizedVolume K)
      (volume : Measure E) B = (volume : Measure E) K ∧ δ < 1 ∧
        VB * angularPowerProfile (1+2/d) δ ≤ VK-VB ∧
        (δ < ((1:ℝ)/10)^Module.finrank ℝ E →
          VB*(4*(d+2)/d^2*(H/(10*r))^(2*Module.finrank ℝ E)) ≤ VK-VB) := by
  dsimp only
  let a := ∫ x : E, x ∂normalizedVolume K
  obtain ⟨r,hr,hV,hδlt,hgap⟩ := convex_variance_deficit_angularProfile_of_criterion hd hAnalytic K hConv hvol hfin
  let B := closedBall a r
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  let d : ℝ := Module.finrank ℝ E
  let H := Metric.hausdorffDist (closure K) B
  let VB := pairDistanceVariance (normalizedVolume B)
  let VK := pairDistanceVariance (normalizedVolume K)
  change VB*angularPowerProfile (1+2/d) δ ≤ VK-VB at hgap
  refine ⟨r,hr,hV,hδlt,hgap,?_⟩
  intro hδ
  change δ < ((1:ℝ)/10)^Module.finrank ℝ E at hδ
  change VB*(4*(d+2)/d^2*(H/(10*r))^(2*Module.finrank ℝ E)) ≤ VK-VB
  have hae : closure K =ᵐ[(volume : Measure E)] K := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hConv.addHaar_frontier volume)
      intro x hx
      exact ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    · rw [sdiff_eq_empty.mpr subset_closure,measure_empty]
  have hdiff : (volume : Measure E).real (B\closure K) = (volume : Measure E).real (B\K) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with x hx
    change (x∈B ∧ x∉closure K) = (x∈B ∧ x∉K)
    exact congrArg (fun p : Prop => x∈B ∧ ¬p) hx
  obtain ⟨_,hVK⟩ := normalizedVolume_convex_closure K hConv
  have hV' : (volume : Measure E) B = (volume : Measure E) (closure K) := hV.trans hVK.symm
  have hne : K.Nonempty := nonempty_of_measure_ne_zero hvol
  have hδ' : (volume : Measure E).real (B\closure K)/(volume : Measure E).real B <
      ((1:ℝ)/10)^Module.finrank ℝ E := by rw [hdiff]; exact hδ
  have hH := convex_hausdorff_ball_power_le_deficit (closure K) isClosed_closure hConv.closure
    (hne.mono subset_closure) (by omega) a r hr hV' hδ'
  change (H/(10*r))^Module.finrank ℝ E ≤
    (volume : Measure E).real (B\closure K)/(volume : Measure E).real B at hH
  rw [hdiff] at hH
  change (H/(10*r))^Module.finrank ℝ E≤δ at hH
  have hH0 : 0≤H := Metric.hausdorffDist_nonneg
  have hPow0 : 0≤(H/(10*r))^Module.finrank ℝ E := pow_nonneg (by positivity) _
  have hHsq := pow_le_pow_left₀ hPow0 hH 2
  have hpow : (H/(10*r))^(2*Module.finrank ℝ E) ≤ δ^2 := by
    rw [Nat.mul_comm 2, pow_mul]
    exact hHsq
  have hVB : 0≤VB := haarPairDistanceVariance_closedBall_nonneg a r hr
  have hdR : 0<d := by
    change 0 < (Module.finrank ℝ E:ℝ)
    exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hc : 0≤4*(d+2)/d^2 := by positivity
  have hcoef : 2*(1+2/d)*((1+2/d)-1)=4*(d+2)/d^2 := by
    field_simp [hdR.ne']
    ring
  have hh := le_max_left (2*(1+2/d)*((1+2/d)-1)*δ^2)
    (if 1≤(1+2/d)*δ then (1-δ)^(1-(1+2/d))-1 else 0)
  have hQ : VB*(4*(d+2)/d^2*δ^2) ≤ VK-VB := by
    have hpre := (mul_le_mul_of_nonneg_left hh hVB).trans hgap
    rw [hcoef] at hpre
    exact hpre
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hc) hVB).trans hQ

#print axioms convex_variance_hausdorff_of_unitBallMoment
end ConvexDistancePolar
