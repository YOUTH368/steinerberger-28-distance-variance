/- SPDX-License-Identifier: MIT -/
-- Integrates exact author-passed native chain and actual thin exclusion.
import EvenWindowStationBridge
import ThinEvenActualExclusionLite
import SixStationExtendedRoot
import LowEvenScalarBridgeGrouped
import MiddleEvenGeometricWithCanonical
set_option warningAsError true
noncomputable section
open Set MeasureTheory DistanceVariancePolar VarianceMiddleEvenCut VarianceRadialSeries
open scoped ENNReal
namespace VarianceShellSeries

/-- The previously verified middle-even root cutoffs agree literally with
the new thin positivity cutoffs. -/
theorem thin_cutoff_middle_eq {d : ℕ} (hlo : 10≤d) (hhi : d≤32) (he : Even d) :
    thinEvenCutoffR d = (middleEvenCutoffNumerator d : ℝ)/1000 := by
  obtain ⟨k,hk⟩ := he
  have h5 : 5≤k := by omega
  have h16 : k≤16 := by omega
  have hd : d=2*k := by omega
  rw [hd]
  interval_cases k <;> norm_num [thinEvenCutoffR,thinEvenCutoffNumerator,middleEvenCutoffNumerator]

/-- Thick interval root uniqueness including positive root, with dimension
six extended to 4/5 and other even dimensions retaining native cutoffs. -/
theorem actualEvenStation_thick_root {d : ℕ} (hlo : 6≤d) (hhi : d≤32) (he : Even d) :
    (∃! t : ℝ, t∈Icc (0:ℝ) (thinEvenCutoffR d) ∧ actualEvenStation d t=0) ∧
    (∀ t∈Icc (0:ℝ) (thinEvenCutoffR d), actualEvenStation d t=0 → 0<t) := by
  by_cases hd : 10≤d
  · rw [thin_cutoff_middle_eq hd hhi he]
    obtain ⟨hx,hbr⟩ := even_actual_station_root hd hhi he
    exact ⟨hx,fun t ht hz => lt_of_le_of_lt (by positivity) (hbr t ht hz).1⟩
  · have hc : d=6 ∨ d=8 := by
      obtain ⟨k,hk⟩ := he
      omega
    rcases hc with rfl | rfl
    · have hx : ∃! t : ℝ, t∈Icc (0:ℝ) (thinEvenCutoffR 6) ∧ actualEvenStation 6 t=0 := by
        rw [actualEvenStation_six_eq]
        simpa only [thinEvenCutoffR,thinEvenCutoffNumerator, show ((800:ℕ):ℝ)/1000=4/5 by norm_num] using
          VarianceDSix.six_station_root_extended
      refine ⟨hx,?_⟩
      intro t ht hz
      obtain ⟨r,hr,hu⟩ := hx
      have hopt := VarianceDSix.optimalRatioSix_spec
      have hopt' : VarianceDSix.optimalRatioSix∈Icc (0:ℝ) (thinEvenCutoffR 6) ∧
          actualEvenStation 6 VarianceDSix.optimalRatioSix=0 := by
        rw [actualEvenStation_six_eq]
        exact ⟨⟨hopt.1.1,hopt.1.2.trans (by norm_num [thinEvenCutoffR,thinEvenCutoffNumerator])⟩,hopt.2⟩
      rw [hu t ⟨ht,hz⟩,← hu _ hopt']
      exact (by norm_num : (0:ℝ)<44872/100000).trans VarianceDSix.optimalRatioSix_bracket.1
    · have hx : ∃! t : ℝ, t∈Icc (0:ℝ) (thinEvenCutoffR 8) ∧ actualEvenStation 8 t=0 := by
        simpa only [thinEvenCutoffR,thinEvenCutoffNumerator,show ((850:ℕ):ℝ)/1000=17/20 by norm_num] using
          eight_actual_station_root
      refine ⟨hx,?_⟩
      intro t ht hz
      obtain ⟨r,hr,hu⟩ := hx
      have hopt := VarianceDEight.optimalRatioEight_spec
      have hopt' : VarianceDEight.optimalRatioEight∈Icc (0:ℝ) (thinEvenCutoffR 8) ∧
          actualEvenStation 8 VarianceDEight.optimalRatioEight=0 := by
        rw [actualEvenStation_eight_eq]
        exact ⟨⟨hopt.1.1,hopt.1.2.trans (by norm_num [thinEvenCutoffR,thinEvenCutoffNumerator])⟩,hopt.2⟩
      rw [hu t ⟨ht,hz⟩,← hu _ hopt']
      exact (by norm_num : (0:ℝ)<6264/10000).trans VarianceDEight.optimalRatioEight_bracket.1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Genuine station positivity above the exact finite cutoff. -/
theorem actualEvenStation_thin_pos {d : ℕ} (hlo : 6≤d) (hhi : d≤32) (he : Even d)
    (hdE : Module.finrank ℝ E=d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1)
    (hcut : thinEvenCutoffR d≤t) : 0<actualEvenStation d t := by
  have hd₀ : 0<d := by omega
  apply (actualEvenStation_pos_iff_window_deriv_pos (by omega) he hdE ht).mpr
  apply thin_even_actual_window_deriv_pos E (ratioWindow_pos hd₀ ht)
    (by simpa [hdE] using hlo) (by simpa [hdE] using hhi) (by simpa [hdE] using he)
  change thinEvenCutoffR (Module.finrank ℝ E) ≤
    normalizedRatio (Module.finrank ℝ E) (ratioWindow d t)
  rw [hdE,normalizedRatio_ratioWindow hd₀ ht]
  exact hcut

/-- Actual all-interval unique stationary ratio in every even rank 6–32.
The ambient parameter supplies the actual geometric derivative comparison. -/
theorem actualEvenStation_full_root {d : ℕ} (hlo : 6≤d) (hhi : d≤32) (he : Even d)
    (hdE : Module.finrank ℝ E=d) :
    ∃! t : ℝ, t∈Ioo (0:ℝ) 1 ∧ actualEvenStation d t=0 := by
  obtain ⟨hx,hpos⟩ := actualEvenStation_thick_root hlo hhi he
  obtain ⟨r,hr,hu⟩ := hx
  have hc : thinEvenCutoffR d<1 := (thinEven_real_certificate hlo hhi he).2.1
  refine ⟨r,⟨⟨hpos r hr.1 hr.2,hr.1.2.trans_lt hc⟩,hr.2⟩,?_⟩
  intro t ht
  by_cases htc : t≤thinEvenCutoffR d
  · exact hu t ⟨⟨ht.1.1.le,htc⟩,ht.2⟩
  · exact False.elim ((actualEvenStation_thin_pos hlo hhi he hdE ht.1
      (le_of_not_ge htc)).ne' ht.2)

#print axioms thin_cutoff_middle_eq
#print axioms actualEvenStation_thick_root
#print axioms actualEvenStation_thin_pos
#print axioms actualEvenStation_full_root
end VarianceShellSeries
