/- SPDX-License-Identifier: MIT -/
import StarBodyRpowDeficitStrong
import StarBodyRpowTailProfile
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar

/-- Universal angular-power profile combining the doubled Pinsker
quadratic and the exact upper-range angular lower envelope. -/
def angularPowerProfile (k δ : ℝ) : ℝ :=
  max (2*k*(k-1)*δ^2) (if 1 ≤ k*δ then (1-δ)^(1-k)-1 else 0)

/-- A single profile bound for bounded positive-mean angular coordinates.
In particular the missing fraction δ is strictly less than one. -/
theorem bounded_rpow_moment_missing_angular_profile {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (g : A → ℝ)
    (hg : Measurable g) (hb : ∀ u, g u ∈ Icc 0 1)
    (k : ℝ) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    let v := ∫ u, g u ∂σ
    let w := v - ∫ u, min (g u) v ∂σ
    let δ := w/v
    0 < v → δ < 1 ∧ v^k * (1+angularPowerProfile k δ) ≤ ∫ u, g u^k ∂σ := by
  dsimp only
  let v := ∫ u, g u ∂σ
  let w := v - ∫ u, min (g u) v ∂σ
  let δ := w/v
  intro hv
  change 0 < v at hv
  change δ < 1 ∧ v^k*(1+angularPowerProfile k δ) ≤ ∫ u,g u^k ∂σ
  have hgI : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hb u).1]; exact (hb u).2)
  have hmI : Integrable (fun u => min (g u) v) σ := Integrable.of_bound
    (hg.min measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (le_min (hb u).1 hv.le)]
      exact (min_le_left _ _).trans (hb u).2)
  have hw : 0 ≤ w := by
    apply sub_nonneg.mpr
    exact integral_mono hmI hgI (fun u => min_le_left _ _)
  have hδ : 0 ≤ δ := div_nonneg hw hv.le
  have hquad := bounded_rpow_moment_missing_quadratic σ g hg hb k hk hk2 hv
  change v^k*(1+2*k*(k-1)*δ^2) ≤ _ at hquad
  have hzero : v^k ≤ ∫ u, g u^k ∂σ := by
    have hN : 0 ≤ 2*k*(k-1)*δ^2 := by positivity
    have hF := mul_le_mul_of_nonneg_left (show 1 ≤ 1+2*k*(k-1)*δ^2 by linarith only [hN])
      (Real.rpow_nonneg hv.le k)
    exact (by linarith only [hF,hquad])
  rcases lt_or_eq_of_le hw with hw'|hw'
  · obtain ⟨hp,hp1,hpδ,hJ⟩ := bounded_rpow_moment_missing_two_bin σ g hg hb k hk hv hw'
    let p := σ.real {u : A | g u ≤ v}
    change 0 < p at hp
    change p < 1 at hp1
    change δ ≤ p at hpδ
    change p*(v-w/p)^k+(1-p)*(v+w/(1-p))^k ≤ _ at hJ
    refine ⟨hpδ.trans_lt hp1,?_⟩
    unfold angularPowerProfile
    by_cases ht : 1 ≤ k*δ
    · rw [if_pos ht]
      have hT := two_bin_rpow_upper_range hp hp1 hk hδ hpδ ht
      have hL : v-w/p = v*(1-δ/p) := by dsimp [δ]; field_simp [hv.ne',hp.ne']
      have hH : v+w/(1-p) = v*(1+δ/(1-p)) := by
        dsimp [δ]; field_simp [hv.ne',sub_ne_zero.mpr hp1.ne']
      have ha : 0 ≤ 1-δ/p := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hpδ))
      have hb' : 0 ≤ 1+δ/(1-p) := by positivity
      rw [hL,hH,Real.mul_rpow hv.le ha,Real.mul_rpow hv.le hb'] at hJ
      have hh := mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg hv.le k)
      have ht' : v^k * (1+((1-δ)^(1-k)-1)) ≤ ∫ u,g u^k ∂σ := by
        nlinarith only [hJ,hh]
      by_cases hcomp : 2*k*(k-1)*δ^2 ≤ (1-δ)^(1-k)-1
      · rw [max_eq_right hcomp]; exact ht'
      · rw [max_eq_left (le_of_not_ge hcomp)]; exact hquad
    · rw [if_neg ht,max_eq_left (by positivity : 0 ≤ 2*k*(k-1)*δ^2)]
      exact hquad
  · have hδ0 : δ=0 := by dsimp [δ]; rw [← hw',zero_div]
    refine ⟨by rw [hδ0]; norm_num,?_⟩
    rw [hδ0]
    simpa [angularPowerProfile] using hzero

#print axioms bounded_rpow_moment_missing_angular_profile
end ConvexDistancePolar
