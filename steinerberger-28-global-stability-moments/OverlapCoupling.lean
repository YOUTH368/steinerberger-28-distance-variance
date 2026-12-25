import WeightedSymmDiff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Filter Set
open scoped Topology ENNReal symmDiff
noncomputable section
namespace GlobalVarianceStability

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def radialCost (x : E) : ℝ≥0∞ := ENNReal.ofReal (‖x‖^2)
def distCost (z : E × E) : ℝ≥0∞ := ENNReal.ofReal (dist z.1 z.2 ^ 2)

theorem measurable_radialCost : Measurable (radialCost : E → ℝ≥0∞) := by
  unfold radialCost
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem distCost_le (z : E × E) : distCost z ≤ 2*radialCost z.1 + 2*radialCost z.2 := by
  unfold distCost radialCost
  have hh : dist z.1 z.2 ^ 2 ≤ 2*‖z.1‖^2+2*‖z.2‖^2 := by
    rw [dist_eq_norm]
    have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_sub_le z.1 z.2)
    nlinarith [sq_nonneg (‖z.1‖-‖z.2‖)]
  apply (ENNReal.ofReal_le_ofReal hh).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def diagonalPlan (C : Measure E) : Measure (E×E) := C.map (fun x => (x,x))

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem diagonalPlan_fst (C : Measure E) : (diagonalPlan C).map Prod.fst = C := by
  unfold diagonalPlan
  have hd : Measurable (fun x : E => (x,x)) := measurable_id.prodMk measurable_id
  rw [Measure.map_map measurable_fst hd]
  exact Measure.map_id'

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem diagonalPlan_snd (C : Measure E) : (diagonalPlan C).map Prod.snd = C := by
  unfold diagonalPlan
  have hd : Measurable (fun x : E => (x,x)) := measurable_id.prodMk measurable_id
  rw [Measure.map_map measurable_snd hd]
  exact Measure.map_id'

variable [SecondCountableTopology E]

theorem measurable_distCost : Measurable (distCost : E × E → ℝ≥0∞) := by
  unfold distCost
  fun_prop

theorem diagonalPlan_cost (C : Measure E) :
    (∫⁻ z, distCost z ∂diagonalPlan C) = 0 := by
  unfold diagonalPlan
  have hd : Measurable (fun x : E => (x,x)) := measurable_id.prodMk measurable_id
  rw [lintegral_map measurable_distCost hd]
  simp [distCost]

/-- Actual coupling with a diagonal common measure and equal-mass residual
measures. The residual product is renormalized, with a separate zero-mass
case. The cost bound does not require finite second moments. -/
theorem common_part_coupling (C L R : Measure E)
    [IsFiniteMeasure L] [IsFiniteMeasure R] (hMass : L univ = R univ) :
    ∃ γ : Measure (E×E), γ.map Prod.fst = C+L ∧ γ.map Prod.snd = C+R ∧
      (∫⁻ z, distCost z ∂γ) ≤
        2*((∫⁻ x, radialCost x ∂L)+(∫⁻ x, radialCost x ∂R)) := by
  by_cases h0 : L univ = 0
  · have hL : L = 0 := Measure.measure_univ_eq_zero.mp h0
    have hR : R = 0 := Measure.measure_univ_eq_zero.mp (hMass.symm.trans h0)
    refine ⟨diagonalPlan C,?_,?_,?_⟩
    · simp [diagonalPlan_fst,hL]
    · simp [diagonalPlan_snd,hR]
    · rw [diagonalPlan_cost]
      exact bot_le
  · let a := L univ
    have ha0 : a ≠ 0 := h0
    have haT : a ≠ ∞ := measure_ne_top _ _
    let η : Measure (E×E) := a⁻¹ • (L.prod R)
    have hF : η.map Prod.fst = L := by
      unfold η
      rw [Measure.map_smul, Measure.map_fst_prod, ← hMass]
      change a⁻¹ • (a • L) = L
      rw [smul_smul, ENNReal.inv_mul_cancel ha0 haT, one_smul]
    have hR : η.map Prod.snd = R := by
      unfold η
      rw [Measure.map_smul, Measure.map_snd_prod]
      change a⁻¹ • (a • R) = R
      rw [smul_smul, ENNReal.inv_mul_cancel ha0 haT, one_smul]
    refine ⟨diagonalPlan C+η, ?_, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_fst, diagonalPlan_fst, hF]
    · rw [Measure.map_add _ _ measurable_snd, diagonalPlan_snd, hR]
    · rw [lintegral_add_measure, diagonalPlan_cost, zero_add]
      have hf : (∫⁻ z : E×E, radialCost z.1 ∂η) = ∫⁻ x, radialCost x ∂L := by
        rw [← lintegral_map measurable_radialCost measurable_fst, hF]
      have hr : (∫⁻ z : E×E, radialCost z.2 ∂η) = ∫⁻ x, radialCost x ∂R := by
        rw [← lintegral_map measurable_radialCost measurable_snd, hR]
      calc
        _ ≤ ∫⁻ z : E×E, 2*radialCost z.1+2*radialCost z.2 ∂η :=
          lintegral_mono distCost_le
        _ = _ := by
          have hm1 : Measurable (fun z : E×E => (2:ℝ≥0∞)*radialCost z.1) :=
            measurable_const.mul (measurable_radialCost.comp measurable_fst)
          have hmf : Measurable (fun z : E×E => radialCost z.1) :=
            measurable_radialCost.comp measurable_fst
          have hms : Measurable (fun z : E×E => radialCost z.2) :=
            measurable_radialCost.comp measurable_snd
          rw [lintegral_add_left hm1,
            lintegral_const_mul 2 hmf, lintegral_const_mul 2 hms, hf,hr,mul_add]

/-- Genuine coupling probability for two restrictions of the same cap of
unit mass, with transport-square cost controlled by their weighted
symmetric difference. -/
theorem restricted_set_coupling (μ : Measure E) {A S : Set E}
    (hmA : MeasurableSet A) (hmS : MeasurableSet S)
    (hA : μ A = 1) (hS : μ S = 1) :
    ∃ γ : Measure (E×E), γ univ = 1 ∧
      γ.map Prod.fst = μ.restrict A ∧ γ.map Prod.snd = μ.restrict S ∧
      (∫⁻ z, distCost z ∂γ) ≤ 2*(∫⁻ x in A ∆ S, radialCost x ∂μ) := by
  let C := μ.restrict (A∩S)
  let L := μ.restrict (A\S)
  let R := μ.restrict (S\A)
  have hC_A : C+L=μ.restrict A := Measure.restrict_inter_add_sdiff _ hmS
  have hC_S : C+R=μ.restrict S := by
    unfold C R
    rw [inter_comm A S]
    exact Measure.restrict_inter_add_sdiff _ hmA
  have hCfin : μ (A∩S) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [hA]) (measure_mono inter_subset_left)
  have hMr : L univ = R univ := by
    unfold L R
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have he₁ : A\S = A\(A∩S) := by ext x; simp
    have he₂ : S\A = S\(A∩S) := by ext x; simp
    rw [he₁,he₂, measure_sdiff inter_subset_left (hmA.inter hmS).nullMeasurableSet hCfin,
      measure_sdiff inter_subset_right (hmA.inter hmS).nullMeasurableSet hCfin,hA,hS]
  let : IsFiniteMeasure L := ⟨by
    unfold L
    rw [Measure.restrict_apply_univ]
    exact (measure_mono sdiff_subset).trans_lt (by rw [hA]; exact ENNReal.one_lt_top)⟩
  let : IsFiniteMeasure R := ⟨by
    unfold R
    rw [Measure.restrict_apply_univ]
    exact (measure_mono sdiff_subset).trans_lt (by rw [hS]; exact ENNReal.one_lt_top)⟩
  obtain ⟨γ,hF,hR,hJ⟩ := common_part_coupling C L R hMr
  rw [hC_A] at hF
  rw [hC_S] at hR
  refine ⟨γ,?_,hF,hR,?_⟩
  · have hh := congrArg (fun ν : Measure E => ν univ) hF
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ, Measure.restrict_apply_univ,hA] using hh
  · have he : μ.restrict (A∆S)=L+R := by
      unfold L R
      rw [Set.symmDiff_def,Measure.restrict_union
        (show Disjoint (A\S) (S\A) from Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.1))
        (hmS.diff hmA)]
    rw [he,lintegral_add_measure]
    exact hJ

#print axioms common_part_coupling
#print axioms restricted_set_coupling

/-- A sequence of actual probability couplings whose squared transport
cost tends to zero, under a bounded saturated reference set, ordinary
symmetric-difference convergence and second-moment convergence. -/
theorem restricted_set_coupling_tendsto_zero (μ : Measure E) {A : ℕ → Set E} {S : Set E}
    (hmA : ∀ n, MeasurableSet (A n)) (hmS : MeasurableSet S)
    (hA : ∀ n, μ (A n)=1) (hS : μ S=1)
    (h₂A : ∀ n, IntegrableOn (fun x : E => ‖x‖^2) (A n) μ)
    (h₂S : IntegrableOn (fun x : E => ‖x‖^2) S μ)
    (B : ℝ) (hB : 0≤B) (hBound : ∀ x ∈ S, ‖x‖^2 ≤ B)
    (hΔ : Tendsto (fun n => μ (A n ∆ S)) atTop (𝓝 0))
    (hM : Tendsto (fun n => ∫ x : E in A n, ‖x‖^2 ∂μ) atTop
      (𝓝 (∫ x : E in S, ‖x‖^2 ∂μ))) :
    ∃ Γ : ℕ → Measure (E×E),
      (∀ n, (Γ n) univ = 1 ∧
        (Γ n).map Prod.fst = μ.restrict (A n) ∧ (Γ n).map Prod.snd = μ.restrict S) ∧
      Tendsto (fun n => ∫⁻ z, distCost z ∂(Γ n)) atTop (𝓝 0) := by
  choose Γ hGammaMass hGammaF hGammaS hGammaCost using
    fun n => restricted_set_coupling μ (hmA n) hmS (hA n) hS
  refine ⟨Γ,fun n => ⟨hGammaMass n,hGammaF n,hGammaS n⟩,?_⟩
  have ht : Tendsto (fun n => ∫⁻ x in A n ∆ S, radialCost x ∂μ) atTop (𝓝 0) :=
    weighted_symmDiff_lintegral_tendsto hmA hmS
      (by rw [hS]; exact ENNReal.one_lt_top) h₂A h₂S
      (fun _ => sq_nonneg _) B hB hBound hΔ hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, Function.comp_def] using
      ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ∞) |>.continuousAt.tendsto.comp ht)
    (fun _ => bot_le) hGammaCost

#print axioms restricted_set_coupling_tendsto_zero
end GlobalVarianceStability
