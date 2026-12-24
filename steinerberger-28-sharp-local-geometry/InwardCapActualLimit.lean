/- SPDX-License-Identifier: MIT -/
import InwardCapActualHaarMoment
import InwardCapMomentLimit
import InwardCapAxialScaling
import ConvexWeightedMomentDefect
import Mathlib.Tactic.FieldSimp
set_option warningAsError true
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal InnerProductSpace Interval Topology

namespace InwardCapMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def capNormalizedDefect (e : E) (h : ℝ) : ℝ :=
  (∫ x : E in openInwardCap e h, 1-‖x‖^2) /
    (volume : Measure E).real (closedBall (0:E) 1)

def capCoefficient (e : E) : ℝ :=
  let L : Submodule ℝ E := ℝ ∙ e
  (2 / ((Module.finrank ℝ E:ℝ)+1)) *
    (volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1) /
    (volume : Measure E).real (closedBall (0:E) 1) *
    (2^(((Module.finrank ℝ E:ℝ)+1)/2)*2/((Module.finrank ℝ E:ℝ)+3))

/-- The exact actual normalized Haar inward-cap radial-defect asymptotic. -/
theorem actual_inward_cap_limit (e : E) (he : ‖e‖=1)
    (hd : 2 ≤ Module.finrank ℝ E) :
    Tendsto (fun h : ℝ => capNormalizedDefect e h /
      h^(((Module.finrank ℝ E:ℝ)+3)/2))
      (𝓝[>] 0) (𝓝 (capCoefficient e)) := by
  let L : Submodule ℝ E := ℝ ∙ e
  let d : ℝ := Module.finrank ℝ E
  let p : ℝ := (d+1)/2
  let C := (2/(d+1))*(volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1) /
    (volume : Measure E).real (closedBall (0:E) 1)
  have hp : 0<p := by dsimp [p,d]; positivity
  have hlim : Tendsto (fun h : ℝ => C*scaledIntegral p h) (𝓝[>] 0)
      (𝓝 (C * (2^p/(p+1)))) :=
    ((scaledIntegral_tendsto hp).mono_left nhdsWithin_le_nhds).const_mul C
  have hcoeff : C * (2^p/(p+1)) = capCoefficient e := by
    unfold capCoefficient C p
    have hdpos : 0≤d := by dsimp [d]; positivity
    have hden : d+3 ≠ 0 := by positivity
    have hden' : (d+1)/2+1 ≠ 0 := by positivity
    field_simp
    dsimp [d]
    ring
  rw [hcoeff] at hlim
  apply hlim.congr'
  have hEv : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h∈Ioc 0 1 := by
    have he₁ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h∈Ioi 0 := self_mem_nhdsWithin
    have he₂ : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h<1 :=
      (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [he₁,he₂] with h hp hlt
    exact ⟨hp,hlt.le⟩
  filter_upwards [hEv] with h hh
  have hhpos : 0<h := hh.1
  have hh1 : h≤1 := hh.2
  unfold capNormalizedDefect
  rw [open_cap_weighted_moment e he hhpos.le hh1 hd]
  change C*scaledIntegral p h =
    ((2/(d+1))*(volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1)*
      (∫ s : ℝ in (1-h)..1, (1-s^2)^p)) /
      (volume : Measure E).real (closedBall (0:E) 1) /
      h^((d+3)/2)
  rw [axialIntegral_scaling hhpos hh1]
  have heq : (d+3)/2=p+1 := by dsimp [p]; ring
  rw [heq]
  change C * scaledIntegral p h =
    ((2/(d+1))*(volume : Measure Lᗮ).real (closedBall (0:Lᗮ) 1)*
      (h^(p+1)*scaledIntegral p h)) /
      (volume : Measure E).real (closedBall (0:E) 1) / h^(p+1)
  generalize scaledIntegral p h = I
  unfold C
  have hpow : h^(p+1) ≠ 0 := (Real.rpow_pos_of_pos hhpos _).ne'
  field_simp

/-- An inward cut forces a competitor to miss the entire open cap, so the
actual normalized radial moment defect is at least the exact cap contribution. -/
theorem normalized_moment_defect_ge_open_cap (K : Set E) (hK : MeasurableSet K)
    (hb : Bornology.IsBounded K) (hV : (volume : Measure E) (closedBall (0:E) 1) =
      (volume : Measure E) K)
    (e : E) (h : ℝ) (hsupport : ∀ x∈K, ⟪e,x⟫_ℝ≤1-h) :
    capNormalizedDefect e h ≤
      (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume K) -
      (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1)) := by
  let B := closedBall (0:E) 1
  let μ := volume (α:=E)
  let T := openInwardCap e h
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBfin : μ B≠∞ := measure_closedBall_lt_top.ne
  have hKfin : μ K≠∞ := hV.symm.trans_ne hBfin
  obtain ⟨R,hR⟩ := hb.subset_closedBall (0:E)
  have hiK : IntegrableOn (fun z:E => ‖z‖^2) K μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall K hK (0:E) R hR hKfin
  have hiB : IntegrableOn (fun z:E => ‖z‖^2) B μ := by
    simpa only [dist_zero_right] using
      ConvexDistancePolarProfileRaw.integrableOn_dist_sq_of_subset_closedBall B hB (0:E) 1 Subset.rfl hBfin
  have hmiss : T ⊆ B\K := by
    intro x hx
    refine ⟨hx.1,?_⟩
    exact fun hk => not_lt_of_ge (hsupport x hk) hx.2
  have hI0 : μ (B\K)≠∞ := measure_ne_top_of_subset sdiff_subset hBfin
  have hO0 : μ (K\B)≠∞ := measure_ne_top_of_subset sdiff_subset hKfin
  have hI : IntegrableOn (fun z : E => 1-‖z‖^2) (B\K) μ :=
    (integrableOn_const hI0).sub (hiB.mono_set sdiff_subset)
  have hIn : ∀ᵐ z ∂μ.restrict (B\K), 0≤1-‖z‖^2 := by
    filter_upwards [ae_restrict_mem (hB.diff hK)] with z hz
    have hzN : ‖z‖≤1 := by simpa only [B,Metric.mem_closedBall,dist_zero_right] using hz.1
    have hs := pow_le_pow_left₀ (norm_nonneg _) hzN 2
    linarith
  have hOn : ∀ᵐ z ∂μ.restrict (K\B), 0≤‖z‖^2-1 := by
    filter_upwards [ae_restrict_mem (hK.diff hB)] with z hz
    have hzN : 1<‖z‖ := by simpa only [B,Metric.mem_closedBall,dist_zero_right,not_le] using hz.2
    have hs := pow_le_pow_left₀ zero_le_one hzN.le 2
    linarith
  have hmono := setIntegral_mono_set hI hIn (ae_of_all μ (fun _ hz => hmiss hz))
  have hOnon := integral_nonneg_of_ae hOn
  rw [ConvexDistancePolar.normalized_moment_defect_eq_weighted K hK hb hV]
  change (∫ z : E in T, 1-‖z‖^2 ∂μ)/μ.real B ≤
    ((∫ z : E in B\K, 1-‖z‖^2 ∂μ)+(∫ z : E in K\B, ‖z‖^2-1 ∂μ))/μ.real B
  exact div_le_div_of_nonneg_right (hmono.trans (le_add_of_nonneg_right hOnon)) measureReal_nonneg

/-- Convex competitors of the equal unit-ball volume need no additional
boundedness, closure or measurability assumption. -/
theorem convex_defect_ge_open_cap (K : Set E) (hcv : Convex ℝ K)
    (hV : (volume : Measure E) (closedBall (0:E) 1) = (volume : Measure E) K)
    (e : E) (h : ℝ) (hsupport : ∀ x∈K, ⟪e,x⟫_ℝ≤1-h) :
    capNormalizedDefect e h ≤
      (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume K) -
      (∫ z : E, ‖z‖^2 ∂ConvexDistancePolar.normalizedVolume (closedBall (0:E) 1)) := by
  obtain ⟨hm,hvol⟩ := ConvexDistancePolar.normalizedVolume_convex_closure K hcv
  have hV' : (volume : Measure E) (closedBall (0:E) 1) =
      (volume : Measure E) (closure K) := hV.trans hvol.symm
  have hb := ConvexDistancePolar.convex_isBounded_of_positive_finite_volume (closure K)
    isClosed_closure.measurableSet hcv.closure
    (hV'.symm.trans_ne (measure_closedBall_pos (volume : Measure E) (0:E) zero_lt_one).ne')
    (hV'.symm.trans_ne measure_closedBall_lt_top.ne)
  have hs' : closure K ⊆ {x | ⟪e,x⟫_ℝ≤1-h} :=
    closure_minimal hsupport (isClosed_le (by fun_prop) continuous_const)
  have hh := normalized_moment_defect_ge_open_cap (closure K)
    isClosed_closure.measurableSet hb hV' e h hs'
  rw [hm] at hh
  exact hh

end InwardCapMoment
#print axioms InwardCapMoment.actual_inward_cap_limit
#print axioms InwardCapMoment.normalized_moment_defect_ge_open_cap

#print axioms InwardCapMoment.convex_defect_ge_open_cap
