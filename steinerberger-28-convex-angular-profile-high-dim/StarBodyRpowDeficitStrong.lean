/- SPDX-License-Identifier: MIT -/
import StarBodyRpowTwoBin
import StarBodyRpowPinskerStrong
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolar

/-- All positive mean bounded angular coordinates satisfy the
doubled quadratic power-divergence deficit, for power between one and two. -/
theorem bounded_rpow_moment_missing_quadratic {A : Type*} [MeasurableSpace A]
    (σ : Measure A) [IsProbabilityMeasure σ] (g : A → ℝ)
    (hg : Measurable g) (hb : ∀ u, g u ∈ Icc 0 1)
    (k : ℝ) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    let v := ∫ u, g u ∂σ
    let w := v - ∫ u, min (g u) v ∂σ
    0 < v →
      v^k * (1+2*k*(k-1)*(w/v)^2) ≤ ∫ u, g u^k ∂σ := by
  dsimp only
  let v := ∫ u, g u ∂σ
  let w := v - ∫ u, min (g u) v ∂σ
  intro hv
  change 0 < v at hv
  have hgI : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hb u).1]; exact (hb u).2)
  have hmI : Integrable (fun u => min (g u) v) σ := Integrable.of_bound
    (hg.min measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (le_min (hb u).1 hv.le)]
      exact (min_le_left _ _).trans (hb u).2)
  have hw : 0 ≤ w := by
    apply sub_nonneg.mpr
    have h := integral_mono hmI hgI (fun u => min_le_left _ _)
    exact h
  have hgkI : Integrable (fun u => g u^k) σ := Integrable.of_bound
    ((Real.continuous_rpow_const (by linarith : 0 ≤ k)).measurable.comp hg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hb u).1 _)]
      exact Real.rpow_le_one (hb u).1 (hb u).2 (by linarith))
  rcases lt_or_eq_of_le hw with hw'|hw'
  · obtain ⟨hp,hp1,hpδ,hJ⟩ := bounded_rpow_moment_missing_two_bin σ g hg hb k hk hv hw'
    let p := σ.real {u : A | g u ≤ v}
    change 0 < p at hp
    change p < 1 at hp1
    change w/v ≤ p at hpδ
    change p*(v-w/p)^k+(1-p)*(v+w/(1-p))^k ≤ _ at hJ
    have hδ : 0 ≤ w/v := div_nonneg hw hv.le
    have hJ2 := two_bin_rpow_quadratic hp hp1 hk hk2 hδ hpδ
    have hL : v-w/p = v*(1-w/v/p) := by field_simp [hv.ne',hp.ne']
    have hH : v+w/(1-p) = v*(1+w/v/(1-p)) := by field_simp [hv.ne',sub_ne_zero.mpr hp1.ne']
    have ha : 0 ≤ 1-w/v/p := by
      have h : w/v/p ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hpδ)
      linarith
    have hb' : 0 ≤ 1+w/v/(1-p) := by positivity
    rw [hL,hH,Real.mul_rpow hv.le ha,Real.mul_rpow hv.le hb'] at hJ
    have hh := mul_le_mul_of_nonneg_left hJ2 (Real.rpow_nonneg hv.le k)
    nlinarith only [hJ,hh]
  · have hJ := (convexOn_rpow hk).map_integral_le
      (Real.continuous_rpow_const (by linarith : 0 ≤ k)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun u => show g u ∈ Ici 0 from (hb u).1) hgI hgkI
    change v^k ≤ _ at hJ
    change v^k*(1+2*k*(k-1)*(w/v)^2) ≤ _
    rw [← hw']
    simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,mul_one] using hJ

#print axioms bounded_rpow_moment_missing_quadratic
end ConvexDistancePolar
