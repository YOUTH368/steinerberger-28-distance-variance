/- SPDX-License-Identifier: MIT -/
import ThinActualSlope
import ThinExactRadialFactor
import ThinEvenUnconditionalScalarBound
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Interval

namespace DistanceVariancePolar
open VarianceCut VarianceDGeFive VarianceQuantitativeConcavity VarianceShellSeries VarianceRadialMonotonic
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The exact finite cutoff inequalities exclude every actual stationary
shell window at or above the cutoff in each even rank 6–32. -/
theorem thin_even_actual_window_deriv_pos {u : ℝ} (hu : 0<u)
    (hlo : 6≤Module.finrank ℝ E) (hhi : Module.finrank ℝ E≤32)
    (he : Even (Module.finrank ℝ E))
    (hcut : let p : ℝ := (Module.finrank ℝ E : ℝ)⁻¹
      thinEvenCutoffR (Module.finrank ℝ E) ≤ u^p/(u+1)^p) :
    0 < deriv (scalarShellVar E) u := by
  let d := Module.finrank ℝ E
  let p : ℝ := (d:ℝ)⁻¹
  let R := (u+1)^p
  let a := u^p
  let t := a/R
  let c := thinEvenCutoffR d
  let δ := (R-a)/(R+a)
  have hd : 0<d := by omega
  have dp : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have ha : 0<a := Real.rpow_pos_of_pos hu _
  have hR : 0<R := Real.rpow_pos_of_pos (by positivity) _
  have hp : 0<p := inv_pos.mpr dp
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) hp
  have ht0 : 0<t := div_pos ha hR
  have ht1 : t<1 := (div_lt_one hR).mpr haR
  have hct : c≤t := hcut
  have hδeq : δ=(1-t)/(1+t) := by
    unfold δ t
    field_simp [hR.ne',show R+a≠0 by positivity]
  have hStrict := thinEven_scalar_bound_unconditional hlo hhi he hct ht1
  apply thin_actual_window_deriv_pos E hu
  change (1+δ^2)*(1-((1-δ^2)/(1+δ^2))^2/(8*(d:ℝ)))^2 *
      (2*(∫ x : ℝ in u..u+1, x^p)/(R+a)) < 1
  have hEr : 2*(∫ x : ℝ in u..u+1, x^p)/(R+a) =
    (1+((1-t)/(1+t))*((1+t^d)/(1-t^d)))/(1+p) :=
    thin_exact_radial_factor hu hd
  have hpinv : p=1/(d:ℝ) := (one_div (d:ℝ)).symm
  rw [hEr,hδeq,hpinv]
  simpa only [thinEvenAngularFactor,thinEvenRadialFactor,thinEvenDeltaR,mul_div_assoc] using hStrict

#print axioms thin_even_actual_window_deriv_pos
end DistanceVariancePolar
