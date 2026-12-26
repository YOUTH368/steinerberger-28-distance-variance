/- SPDX-License-Identifier: MIT -/
import EvenRatioWindowCalculus
import MiddleEvenErrors
import UniqueDGe33Thick

set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory DistanceVariancePolar VarianceCut
open VarianceRadialSeries GenericAngularODE VarianceAngularSeries
open scoped Topology
namespace VarianceShellSeries

theorem normalizedRatio_ratioWindow {d : ℕ} (hd : 0 < d) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) : normalizedRatio d (ratioWindow d t) = t := by
  have hu := ratioWindow_pos hd ht
  have hq : 0 < 1-t^d := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd.ne')
  apply (pow_left_inj₀ (normalizedRatio_mem hd hu).1.le ht.1.le hd.ne').mp
  rw [normalizedRatio_pow hd hu.le]
  unfold ratioWindow
  field_simp [hq.ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Volume-coordinate variance agrees with the same actual series used by
finite even root certificates, for every dimension at least 3. -/
theorem actualEvenSeries_window_eq {d : ℕ} (hd : 3≤d) (hdE : Module.finrank ℝ E=d)
    {u : ℝ} (hu : 0<u) :
    scalarShellVar E u = shellVarianceScalar d (evenC d) (normalizedRatio d u) := by
  let n := d-1
  have hn : n+1=d := by dsimp [n]; omega
  have h := actual_shell_variance_explicit_ambient (E:=E) (n:=n) (by dsimp [n]; omega)
    (hdE.trans hn.symm) hu
  have hCoeff : evenC d = angularCoeff (sphereExponent n) := by
    funext j
    unfold evenC
    rw [← hn,cast_middle_coef_eq_angular]
  rw [← hCoeff,hn] at h
  rw [← shell_variance_eq E hu.le]
  exact h

/-- Exact chain rule relating the geometric volume-window derivative and the
actual even station factor. Both scalar multipliers are strictly positive
on (0,1). Valid for all even dimensions ≥4, not just 10–32. -/
theorem actualEvenStation_window_deriv_identity {d : ℕ} (hd : 3≤d) (he : Even d)
    (hdE : Module.finrank ℝ E=d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    deriv (scalarShellVar E) (ratioWindow d t) * ((d:ℝ)*t^(d-1)/(1-t^d)^2) =
      t^(d-1)*(shellQ d t)^(-5-2/(d:ℝ))*actualEvenStation d t := by
  have hd₀ : 0 < d := by omega
  let n := d-1
  have hn : n+1=d := by dsimp [n]; omega
  have hCoeff : evenC d = angularCoeff (sphereExponent n) := by
    funext j
    unfold evenC
    rw [← hn,cast_middle_coef_eq_angular]
  have hC : Summable fun j => |evenC d j| := by
    rw [hCoeff]
    exact angular_volume_coeff_summable (by dsimp [n]; omega)
  have hW := seriesW_hasDerivAt hd₀ (evenC d) hC
    (fun j _ => nonresonance_of_even he j) ht
  have hScalar := shellVarianceScalar_hasDerivAt hd₀ (evenC d) (seriesJ d (evenC d)) ht hW
  have hU := ratioWindow_hasDerivAt hd₀ ht
  have hWindowDeriv : HasDerivAt (scalarShellVar E)
      (deriv (scalarShellVar E) (ratioWindow d t)) (ratioWindow d t) := by
    rw [(scalarShellVar_hasDerivAt E (ratioWindow d t)).deriv]
    exact scalarShellVar_hasDerivAt E (ratioWindow d t)
  have hWindow := hWindowDeriv.comp t hU
  have hEq : shellVarianceScalar d (evenC d) =ᶠ[𝓝 t] scalarShellVar E ∘ ratioWindow d := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have h := actualEvenSeries_window_eq hd hdE (ratioWindow_pos hd₀ hx)
    rw [normalizedRatio_ratioWindow hd₀ hx] at h
    exact h.symm
  have hw := (hWindow.congr_of_eventuallyEq hEq).deriv
  exact hw.symm.trans hScalar.deriv

/-- No extra root of the actual even station function can occur where the
actual normalized volume-window derivative is strictly positive. -/
theorem actualEvenStation_pos_iff_window_deriv_pos {d : ℕ} (hd : 3≤d) (he : Even d)
    (hdE : Module.finrank ℝ E=d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    0 < actualEvenStation d t ↔ 0 < deriv (scalarShellVar E) (ratioWindow d t) := by
  have hd₀ : 0 < d := by omega
  have hq : 0 < shellQ d t := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd₀.ne')
  have hP : 0 < t^(d-1)*(shellQ d t)^(-5-2/(d:ℝ)) :=
    mul_pos (pow_pos ht.1 _) (Real.rpow_pos_of_pos hq _)
  have hU := ratioWindow_deriv_pos hd₀ ht
  have h := actualEvenStation_window_deriv_identity hd he hdE ht
  constructor
  · intro hs
    have hp := mul_pos hP hs
    rw [← h] at hp
    exact pos_of_mul_pos_left hp hU.le
  · intro hw
    have hp := mul_pos hw hU
    rw [h] at hp
    exact pos_of_mul_pos_right hp hP.le

theorem actualEvenStation_zero_iff_window_deriv_zero {d : ℕ} (hd : 3≤d) (he : Even d)
    (hdE : Module.finrank ℝ E=d) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    actualEvenStation d t = 0 ↔ deriv (scalarShellVar E) (ratioWindow d t) = 0 := by
  have hd₀ : 0 < d := by omega
  have hq : 0 < shellQ d t := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le hd₀.ne')
  have hP : 0 < t^(d-1)*(shellQ d t)^(-5-2/(d:ℝ)) :=
    mul_pos (pow_pos ht.1 _) (Real.rpow_pos_of_pos hq _)
  have hU := ratioWindow_deriv_pos hd₀ ht
  have h := actualEvenStation_window_deriv_identity hd he hdE ht
  constructor
  · intro hs
    rw [hs,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hU.ne'
  · intro hw
    rw [hw,zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hP.ne'

#print axioms ratioWindow_pos
#print axioms normalizedRatio_ratioWindow
#print axioms ratioWindow_hasDerivAt
#print axioms ratioWindow_deriv_pos
#print axioms actualEvenSeries_window_eq
#print axioms actualEvenStation_window_deriv_identity
#print axioms actualEvenStation_pos_iff_window_deriv_pos
#print axioms actualEvenStation_zero_iff_window_deriv_zero
end VarianceShellSeries
