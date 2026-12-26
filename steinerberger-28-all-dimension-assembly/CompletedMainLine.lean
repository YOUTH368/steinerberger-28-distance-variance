/- SPDX-License-Identifier: MIT -/
import CompletedMainFromUnit
import CanonicalLineMaster
import UnitSharpLine

set_option warningAsError true
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal

namespace ShellCanonicalIso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- In dimension one, the physical volume of a centered ball of radius r
is exactly 2r, independently of the chosen Euclidean ambient. -/
theorem closedBall_volume_dim_one (hd : Module.finrank ℝ E = 1) (r : ℝ) :
    (volume : Measure E) (closedBall (0:E) r) = ENNReal.ofReal (2*r) := by
  let L : E ≃ₗᵢ[ℝ] ℝ := sameFinrankIsometry (by simp [hd])
  have hpre : L ⁻¹' closedBall (0:ℝ) r = closedBall (0:E) r := by
    simpa only [L.map_zero] using closedBall_preimage_isometry L (0:E) r
  rw [←hpre,L.measurePreserving.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Real.volume_closedBall]

/-- Unconditional sharp fixed-volume variance and full equality classification
in every rank-one Euclidean ambient, over all Lebesgue-completed sets
of prescribed positive finite physical volume. The minimum is v²/18
and the optimizer is a closed ball of radius v/2, up to translation
and volume-null changes. No moment condition is imposed on competitors. -/
theorem fixedVolumeCompletedMain_dim_one (hd : Module.finrank ℝ E = 1) :
    ∀ v : ℝ≥0∞, v ≠ 0 → v ≠ ∞ →
      fixedSharpCompletedValue (E:=E) v = ENNReal.ofReal (v.toReal^2/18) ∧
      fixedCompetitor v (closedBall (0:E) (v.toReal/2)) ∧
      pairExtendedVariance (fixedUniform v (closedBall (0:E) (v.toReal/2))) =
        ENNReal.ofReal (v.toReal^2/18) ∧
      ∀ S : Set E, NullMeasurableSet S (volume : Measure E) →
        (volume : Measure E) S=v →
        ENNReal.ofReal (v.toReal^2/18) ≤ pairExtendedVariance (fixedUniform v S) ∧
        (pairExtendedVariance (fixedUniform v S)=ENNReal.ofReal (v.toReal^2/18) ↔
          ∃ z : E, S=ᵐ[(volume : Measure E)] closedBall z (v.toReal/2)) := by
  have hdpos : 0 < Module.finrank ℝ E := by omega
  have hunit := canonicalShapeAt_dim_one (E:=E) 1 one_ne_zero ENNReal.one_ne_top hd
  obtain ⟨c,_,hc,hm⟩ := fixedVolumeCompletedMain_of_unit hdpos hunit
  rw [completed_unitSharpCoefficient_dim_one hd] at hc
  subst c
  intro v hv hvt
  obtain ⟨hval,a,b,_,hab,hphase,hB,hBval,hmin,_⟩ := hm v hv hvt
  have ha0 : a=0 := hphase.mpr (by omega)
  subst a
  have hC : ENNReal.ofReal ((1:ℝ)/18 * v.toReal^(2/(Module.finrank ℝ E:ℝ))) =
      ENNReal.ofReal (v.toReal^2/18) := by
    rw [hd,Nat.cast_one,div_one,Real.rpow_two]
    congr 1
    ring
  rw [hC] at hval hBval hmin
  let r := Real.sqrt b
  have hr : 0<r := Real.sqrt_pos.2 hab
  have hs : r^2=b := Real.sq_sqrt hab.le
  have hsh : squaredShell (E:=E) 0 b = closedBall (0:E) r := by
    simpa only [hs] using squaredShell_zero_eq_closedBall (E:=E) r hr.le
  rw [hsh] at hB hBval hmin
  have hvr := (closedBall_volume_dim_one (E:=E) hd r).symm.trans hB.2.1
  have hreal := congrArg ENNReal.toReal hvr
  rw [ENNReal.toReal_ofReal (by positivity : 0≤2*r)] at hreal
  have hR : r=v.toReal/2 := by linarith
  rw [hR] at hB hBval hmin
  refine ⟨hval,hB,hBval,?_⟩
  intro S hSm hSv
  obtain ⟨hl,he⟩ := hmin S hSm hSv
  exact ⟨hl,by simpa only [translated_closedBall_preimage] using he⟩

#print axioms closedBall_volume_dim_one
#print axioms fixedVolumeCompletedMain_dim_one
end ShellCanonicalIso
