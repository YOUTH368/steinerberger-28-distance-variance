/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option warningAsError true
set_option maxHeartbeats 100000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Interval
namespace VarianceQuantitativeConcavity

/-- Exact normalized first moment of the radial shell window in terms
of the inner/outer radius ratio (rather than its logarithm). -/
theorem thin_exact_radial_factor {u : ℝ} (hu : 0<u) {d : ℕ} (hd : 0<d) :
    let p : ℝ := (d:ℝ)⁻¹
    let R := (u+1)^p
    let a := u^p
    let t := a/R
    2*(∫ x : ℝ in u..u+1, x^p)/(R+a) =
      (1+((1-t)/(1+t))*((1+t^d)/(1-t^d)))/(1+p) := by
  intro p R a t
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0<p := inv_pos.mpr dp
  have ha : 0<a := Real.rpow_pos_of_pos hu _
  have hR : 0<R := Real.rpow_pos_of_pos (by positivity) _
  have haR : a<R := Real.rpow_lt_rpow hu.le (by linarith) hp
  have hv : 0<R+a := by positivity
  have hu1 : 0<u+1 := by positivity
  have htp : t^d=u/(u+1) := by
    unfold t R a p
    rw [div_pow,Real.rpow_inv_natCast_pow hu.le hd.ne',
      Real.rpow_inv_natCast_pow (by positivity : 0≤u+1) hd.ne']
  have hδ : (1-t)/(1+t)=(R-a)/(R+a) := by
    unfold t
    field_simp [hR.ne',hv.ne']
  have hq : 1-u/(u+1) ≠ 0 := by
    have := (div_lt_one hu1).mpr (show u<u+1 by linarith)
    linarith
  have hRatio : (1+t^d)/(1-t^d)=2*u+1 := by
    rw [htp]
    field_simp [hu1.ne',hq]
    ring
  have hI : (∫ x : ℝ in u..u+1, x^p)=((u+1)*R-u*a)/(p+1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p))]
    rw [Real.rpow_add (by positivity : 0<u+1),Real.rpow_add hu,
      Real.rpow_one,Real.rpow_one]
    unfold R a
    ring
  rw [hδ,hRatio,hI]
  field_simp [hv.ne',show p+1≠0 by positivity,show 1+p≠0 by positivity]
  ring

theorem thin_delta_le_of_ratio_le {c t : ℝ} (hc : 0≤c) (hct : c≤t) :
    (1-t)/(1+t)≤(1-c)/(1+c) := by
  have ht : 0≤t := hc.trans hct
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<1+t) (by positivity : (0:ℝ)<1+c)).mpr
  nlinarith

#print axioms thin_exact_radial_factor
#print axioms thin_delta_le_of_ratio_le
end VarianceQuantitativeConcavity
