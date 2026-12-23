/- SPDX-License-Identifier: MIT -/
import SymmetricCapMassSquared
import ConvexAnnulusVarianceUpper
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarSharp
open ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Equal-volume centrally normalized convex cap-shaving witness with a squared
variance upper bound of exact order h^(d+3) and Hausdorff distance comparable
to h. The lower stability result is separate. -/
theorem cap_shaving_variance_sharpness_witness
    (hd : 2≤Module.finrank ℝ E) (e : E) (he : ‖e‖=1)
    (h : ℝ) (hh : 0<h)
    (hsmall : h≤1/(64*8^(Module.finrank ℝ E-1))) :
    let B := closedBall (0:E) 1
    ∃ K : Set E, IsClosed K ∧ Convex ℝ K ∧
      (volume : Measure E) K=(volume : Measure E) B ∧
      (∫ x : E,x ∂normalizedVolume K)=0 ∧
      h/2≤Metric.hausdorffDist K B ∧ Metric.hausdorffDist K B≤h ∧
      (pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B))^2 ≤
        12544*8^(Module.finrank ℝ E-1)*h^(Module.finrank ℝ E+3) := by
  dsimp only
  let B := closedBall (0:E) 1
  let n := Module.finrank ℝ E-1
  let ε := (volume : Measure E).real (B\capTruncation e h)/(volume : Measure E).real B
  have hA : 1≤(8:ℝ)^n := one_le_pow₀ (by norm_num)
  have hApos : 0<(8:ℝ)^n := by positivity
  have hs : h*(64*8^n)≤1 := (le_div_iff₀ (by positivity : 0<64*(8:ℝ)^n)).mp hsmall
  have hh1 : h≤1/2:= by nlinarith only [hs,mul_le_mul_of_nonneg_left hA (show 0≤64*h by positivity)]
  have hεsmall := symmetric_cap_mass_small e he hd h hh hsmall
  obtain ⟨K,hK,hcv,hV,hc,hIn,hOut,hδ,hLo,hHi⟩ := capTruncation_equal_volume_annulus e he
    (by omega) h hh hh1 hεsmall
  let δ := (volume : Measure E).real (B\K)/(volume : Measure E).real B
  have hδ0 : 0≤δ := div_nonneg measureReal_nonneg measureReal_nonneg
  have hε0 : 0≤ε := div_nonneg measureReal_nonneg measureReal_nonneg
  have hδsmall : δ≤h/4 := hδ.trans hεsmall
  have hAnn := annulus_variance_difference_abs_le K hK.measurableSet (by omega) h hh hh1
    hIn hOut hV hc hδsmall
  have hεsq := symmetric_cap_mass_sq_upper e he (by omega) h hh (by linarith)
  change ε^2≤4*8^n*h^(Module.finrank ℝ E+1) at hεsq
  let G := pairDistanceVariance (normalizedVolume K)-pairDistanceVariance (normalizedVolume B)
  change |G|≤56*h*δ at hAnn
  have hAnn' : |G|≤56*h*ε := hAnn.trans (mul_le_mul_of_nonneg_left hδ (by positivity))
  have hGsq := pow_le_pow_left₀ (abs_nonneg G) hAnn' 2
  rw [sq_abs,mul_pow,mul_pow] at hGsq
  refine ⟨K,hK,hcv,hV,hc,hLo,hHi,?_⟩
  change G^2≤12544*8^n*h^(Module.finrank ℝ E+3)
  have hprod := mul_le_mul_of_nonneg_left hεsq (show 0≤56^2*h^2 by positivity)
  calc
    _≤_:=hGsq
    _≤_:=hprod
    _=_:=by rw [show Module.finrank ℝ E+3=2+(Module.finrank ℝ E+1) by omega,pow_add]; ring
#print axioms cap_shaving_variance_sharpness_witness
end ConvexDistancePolarSharp
