/- SPDX-License-Identifier: MIT -/
import ExplicitProfileSqrtHeightRate
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar InwardCapMoment

/-- Convert a nonnegative truncated error power estimate into its exact
real-root bound. This lemma records the regime in which the truncation
can be removed. -/
theorem truncated_profile_power_implies_root {t A B:ℝ} {n:ℕ}
    (ht:0≤t) (hA:0<A) (hn:0<n)
    (hP:A*(min t 1)^n≤B) :
    0≤B ∧ min t 1≤(B/A)^((n:ℝ)⁻¹) ∧
      (B<A→t≤(B/A)^((n:ℝ)⁻¹)) := by
  have hmin : 0≤min t 1 := le_min ht zero_le_one
  have hB : 0≤B := (mul_nonneg hA.le (pow_nonneg hmin _)).trans hP
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hnInv : 0<(n:ℝ)⁻¹ := inv_pos.2 hn'
  have hPow : (min t 1)^n≤B/A := (le_div_iff₀ hA).2 (by simpa [mul_comm] using hP)
  have hRoot := Real.rpow_le_rpow (pow_nonneg hmin n) hPow hnInv.le
  rw [←Real.rpow_natCast,←Real.rpow_mul hmin,mul_inv_cancel₀ hn'.ne',Real.rpow_one] at hRoot
  refine ⟨hB,hRoot,?_⟩
  intro hBA
  have hLT : (B/A)^((n:ℝ)⁻¹)<1 := by
    have H := Real.rpow_lt_rpow (div_nonneg hB hA.le) ((div_lt_one hA).2 hBA) hnInv
    simpa using H
  have ht1 : t<1 := by
    by_contra! H
    have Hmin : min t 1=1 := min_eq_right H
    rw [Hmin] at hRoot
    linarith
  simpa [min_eq_left ht1.le] using hRoot

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Dimension-dependent explicit Hölder bound on the actual profile
deviation at each calibrated-disk point. If its explicit budget is
less than the displayed coefficient, the true untruncated deviation
is bounded by the same root. -/
theorem variance_profile_root_modulus_sqrt_height
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    (K:Set E) (hAdm:unitAdmissible K)
    {h:ℝ} (hh:0<h) (hSmall:h≤varianceSqrtHeightCutoff E)
    (hH:unitHausdorff K=h) (e:E) (he:‖e‖=1) (hApex:(1+h)•e∈closure K)
    (x:((ℝ∙e)ᗮ)) (hx:x∈closedBall 0 (calibratedRadius (Module.finrank ℝ E:ℝ))) :
    let A := (unitVarianceConversionFactor E/2)*profileResidualCoercivity e₀
    let B := unitVarianceRatio K-sharpUnitCoefficient e₀+
      (100*outwardSharpMomentCoefficient e₀+
        unitVarianceConversionFactor E*outwardMomentErrorCoefficient e₀)*Real.sqrt h
    let p := ((Module.finrank ℝ E+1:ℕ):ℝ)⁻¹
    0≤B ∧ min |axisTopDeviation (closure K) e he h x| 1≤(B/A)^p ∧
      (B<A→|axisTopDeviation (closure K) e he h x|≤(B/A)^p) := by
  dsimp only
  have hk := unitVarianceConversionFactor_pos e₀ he₀ hd
  have hc := profileResidualCoercivity_pos e₀ hd
  have hQ := variance_profile_coercivity_sqrt_height e₀ he₀ hd K hAdm hh hSmall hH e he hApex x hx
  exact truncated_profile_power_implies_root (abs_nonneg _) (mul_pos (by positivity) hc) (by omega) hQ

end SharpMomentGeometry
#print axioms SharpMomentGeometry.truncated_profile_power_implies_root
#print axioms SharpMomentGeometry.variance_profile_root_modulus_sqrt_height
