/- SPDX-License-Identifier: MIT -/
import UnitBallMassPower
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem unitBall_inverse_distance_lintegral
    (hd:2≤Module.finrank ℝ E) (e:E) :
    (∫⁻ y:E, ENNReal.ofReal (‖e-y‖⁻¹) ∂(unitBallProb:Measure E))≤5 := by
  let β := (unitBallProb:Measure E)
  let _ : IsProbabilityMeasure β := unitBallProb_isProbabilityMeasure
  let S := fun n:ℕ=>closedBall e ((2:ℝ)⁻¹^n)
  let g := fun n:ℕ=> (S n).indicator (fun _=>ENNReal.ofReal ((2:ℝ)^(n+1)))
  have hg : ∀ n, Measurable (g n) := fun n=>measurable_const.indicator measurableSet_closedBall
  have hpoint : ∀ y:E,ENNReal.ofReal (‖e-y‖⁻¹)≤1+∑' n,g n y := by
    intro y
    let r := ‖e-y‖
    by_cases h : r⁻¹≤1
    · exact (show ENNReal.ofReal (‖e-y‖⁻¹)≤1 by simpa [r] using ENNReal.ofReal_le_ofReal h).trans le_self_add
    · have hr : 0<r := by
        have hn : r≠0 := by intro hz; simp [hz] at h
        exact lt_of_le_of_ne (norm_nonneg _) hn.symm
      have hex : ∃ n:ℕ,r⁻¹ < (2:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex≠0 by
        intro hz; have H := Nat.find_spec hex; rw [hz,pow_zero] at H; exact h H.le)
      have hb : r⁻¹ < (2:ℝ)^(n+1) := by simpa [hn] using Nat.find_spec hex
      have ha : (2:ℝ)^n≤r⁻¹ := le_of_not_gt (Nat.find_min hex (by omega))
      have hmem : y∈S n := by
        change y∈closedBall e ((2:ℝ)⁻¹^n)
        rw [mem_closedBall,dist_eq_norm,norm_sub_rev,inv_pow]
        exact (le_inv_comm₀ hr (by positivity)).2 ha
      have H : ENNReal.ofReal (‖e-y‖⁻¹)≤g n y := by
        unfold g
        rw [indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal hb.le
      exact H.trans ((ENNReal.le_tsum n).trans le_add_self)
  have hterm : ∀ n:ℕ, (∫⁻ y:E,g n y ∂β)≤2*(2⁻¹:ℝ≥0∞)^n := by
    intro n
    have hq : 0≤(2:ℝ)⁻¹^n := by positivity
    have hq1 : (2:ℝ)⁻¹^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmass := unitBallProb_real_closedBall_le_pow (E:=E) e hq
    have hmass2 : β.real (S n)≤((2:ℝ)⁻¹^n)^2 :=
      by
      apply hmass.trans
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
      rw [hm,pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq hq1)
    have hmass3 : β (S n)≤ENNReal.ofReal (((2:ℝ)⁻¹^n)^2) := by
      rw [←ENNReal.ofReal_toReal (measure_ne_top β (S n))]
      exact ENNReal.ofReal_le_ofReal hmass2
    unfold g
    rw [lintegral_indicator_const measurableSet_closedBall]
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^(n+1))*ENNReal.ofReal (((2:ℝ)⁻¹^n)^2) :=
        mul_le_mul_right hmass3 _
      _ = 2*(2⁻¹:ℝ≥0∞)^n := by
        rw [←ENNReal.ofReal_mul (by positivity)]
        have H : (2:ℝ)^(n+1)*((2:ℝ)⁻¹^n)^2=2*(2:ℝ)⁻¹^n := by
          rw [pow_succ,inv_pow]
          field_simp
        rw [H,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_pow (by norm_num)]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
  calc
    _ ≤ ∫⁻ y:E,1+∑' n,g n y ∂β := lintegral_mono hpoint
    _ = 1+∑' n,∫⁻ y:E,g n y ∂β := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
        lintegral_tsum (fun n=>(hg n).aemeasurable)]
    _ ≤ 1+∑' n,2*(2⁻¹:ℝ≥0∞)^n := add_le_add_right (ENNReal.tsum_le_tsum hterm) _
    _ = 5 := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]; norm_num

theorem unitBall_inverse_distance_integrable_bound
    (hd:2≤Module.finrank ℝ E) (e:E) :
    Integrable (fun y:E=>‖e-y‖⁻¹) (unitBallProb:Measure E) ∧
    (∫ y:E,‖e-y‖⁻¹ ∂(unitBallProb:Measure E))≤5 := by
  let β := (unitBallProb:Measure E)
  have h := unitBall_inverse_distance_lintegral hd e
  have hn : 0≤ᵐ[β] (fun y:E=>‖e-y‖⁻¹) := ae_of_all _ (fun _=>by positivity)
  have hm : Measurable (fun y:E=>‖e-y‖⁻¹) := by fun_prop
  have hi : Integrable (fun y:E=>‖e-y‖⁻¹) β :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).2 (h.trans_lt (by norm_num))⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (by norm_num) h).trans_eq (by norm_num)
end ConvexDistancePolar
#print axioms ConvexDistancePolar.unitBall_inverse_distance_lintegral
#print axioms ConvexDistancePolar.unitBall_inverse_distance_integrable_bound
