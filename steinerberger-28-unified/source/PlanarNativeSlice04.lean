import PlanarNativeSlice03

set_option warningAsError true
namespace NativeLow
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Laplacian Topology ENNReal
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
namespace VarianceCut

open scoped ENNReal
open VarianceKernelAverage VarianceRegularizedAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem innerSpaceMean_pos_of_centeredCappedLaw {c : ℝ≥0∞} {μ : Measure E}
    (hμ : CenteredCappedLaw c μ) :
    0 < innerSpaceMean μ μ := by
  let := hμ.probability
  have hsing (x : E) : μ {x} = 0 := by
    apply le_antisymm ((hμ.cap {x}).trans_eq ?_) bot_le
    simp
  have hPotentialPos (x : E) : 0 < distancePotential μ x := by
    unfold distancePotential
    apply (integral_pos_iff_support_of_nonneg (fun y => norm_nonneg (x-y))
      (integrable_potential_slice μ x hμ.firstMoment)).2
    have hs : Function.support (fun y : E => ‖x-y‖) = {x}ᶜ := by
      ext y
      simp [sub_eq_zero, ne_comm]
    rw [hs, measure_compl (measurableSet_singleton x) (measure_ne_top μ _), hsing, measure_univ, tsub_zero]
    simp
  rw [← potential_integral μ μ hμ.firstMoment hμ.firstMoment]
  apply (integral_pos_iff_support_of_nonneg (fun x => (hPotentialPos x).le)
    (integrable_distancePotential μ μ hμ.firstMoment hμ.firstMoment)).2
  have hs : Function.support (distancePotential μ) = Set.univ := by
    ext x
    simp [Function.mem_support, (hPotentialPos x).ne']
  rw [hs, measure_univ]
  simp

omit [Nontrivial E] in
/-- Every centered minimizer under a finite nonzero density cap in dimension at least four
is the capped Euclidean volume restricted to a concentric spherical shell; the inner
radius is allowed to be zero. This theorem does not claim minimizer existence. -/
theorem pair_variance_minimizer_shell_dim_ge_four
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let := hμ.probability
  apply pair_variance_minimizer_shell_if_profile_strictly_convex hc hc₀ hμ hmin
  intro ψ _ hψ
  obtain ⟨e,he⟩ := exists_norm_eq E (by norm_num : 0 ≤ (1:ℝ))
  let p (s : ℝ) := kernelAverage μ (fun w : E => ‖w‖) (Real.sqrt s • e)
  let K := 2*innerSpaceMean μ μ
  have hK : 0 < K := mul_pos (by norm_num) (innerSpaceMean_pos_of_centeredCappedLaw hμ)
  have hp : StrictConcaveOn ℝ (Ici 0) p :=
    strictConcaveOn_kernelAverage_norm_squared_radius μ hμ.firstMoment hd
      (pair_variance_minimizer_rotation_invariant hμ hmin) e he
  have hEq {s : ℝ} (hs : 0 ≤ s) : ψ s = s - K * p s := by
    have hn : ‖Real.sqrt s • e‖^2 = s := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs]
    have hh := hψ (Real.sqrt s • e)
    rw [hn] at hh
    exact hh.symm
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ici (0:ℝ)) hx hy ha.le hb.le hab
  have hp' := hp.2 hx hy hxy ha hb hab
  rw [hEq hz, hEq hx, hEq hy]
  simp only [smul_eq_mul] at hp' ⊢
  nlinarith [mul_lt_mul_of_pos_left hp' hK]

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_shell_dim_ge_four

namespace VarianceCut

open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem pair_variance_minimizer_shell_dim_ge_four_pos_width
    {c : ℝ≥0∞} {μ : Measure E} (hc : c < ∞) (hc₀ : c ≠ 0)
    (hμ : CenteredCappedLaw c μ)
    (hmin : ∀ ν : Measure E, CenteredCappedLaw c ν →
      pairDistanceVariance μ ≤ pairDistanceVariance ν)
    (hd : 4 ≤ Module.finrank ℝ E) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      μ = (c • (volume : Measure E)).restrict {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b} := by
  obtain ⟨a,b,ha,hab,hEq⟩ := pair_variance_minimizer_shell_dim_ge_four hc hc₀ hμ hmin hd
  refine ⟨a,b,ha,lt_of_le_of_ne hab ?_,hEq⟩
  intro hab'
  subst b
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let := hμ.probability
  let S : Set E := {x : E | a ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ a}
  have hS : S ⊆ Metric.sphere 0 (Real.sqrt a) := by
    intro x hx
    have hx' : a = ‖x‖^2 := le_antisymm hx.1 hx.2
    rw [Metric.mem_sphere, dist_zero_right, hx', Real.sqrt_sq (norm_nonneg _)]
  have hvol : (volume : Measure E) S = 0 :=
    measure_mono_null hS (Measure.addHaar_sphere volume _ _)
  have hMass := congrArg (fun ν : Measure E => ν Set.univ) hEq
  change μ Set.univ = ((c • (volume : Measure E)).restrict S) Set.univ at hMass
  rw [measure_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Measure.smul_apply, hvol, smul_zero] at hMass
  exact one_ne_zero hMass

end VarianceCut
#print axioms VarianceCut.pair_variance_minimizer_shell_dim_ge_four_pos_width


end NativeLow
