/- SPDX-License-Identifier: MIT -/
import ShellThirdOptimalBridge
import ShellVarianceArbitraryVolume
set_option warningAsError true
noncomputable section
open Filter Set MeasureTheory Metric
open scoped ENNReal Topology
open ShellHighDimScalar VarianceCut DistanceVariancePolar VarianceSphereHeight VarianceDGeFive DistanceVarianceSet
namespace VarianceRadialError

def rootThirdCoefficient (r : ℝ) : ℝ :=
  actualHighDimThirdCoefficient (volumeParameter r)

/-- Conditional bridge: once the actual third Taylor expansion holds on
one positive compact interval, the attained shell infimum has the explicit
third-order optimized expansion. No finite-dimensional optimality is
assumed: the existing actual Borel optimizer theorem supplies it. -/
theorem shell_inf_third_value_of_expansion {r K : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2) (hK : 0<K)
    (hExp : ∀ᶠ n : ℕ in atTop, ∀ v∈Icc (volumeParameter r/2) (2*volumeParameter r),
      |actualShellVariance n v-(1/(2*((n:ℝ)+1))+actualHighDimCoefficient v/((n:ℝ)+1)^2+
        actualHighDimThirdCoefficient v/((n:ℝ)+1)^3)|≤K/((n:ℝ)+1)^4) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      let t : ℝ := 1/((n:ℝ)+1)
      |shellVarianceInf n -(t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+
        t^3*rootThirdCoefficient r)|≤C*t^4 := by
  classical
  have hex : ∀ n : ℕ, ∃ u : ℝ, 5≤n+1 →
      0≤u ∧ actualShellVariance n u=shellVarianceInf n ∧
      ∀ v≥0, actualShellVariance n u≤actualShellVariance n v := by
    intro n
    by_cases hn : 5≤n+1
    · obtain ⟨u,hu,hI,hmin,_,_⟩ := normalized_borel_optimum_eq_shellInf (n:=n) hn
      refine ⟨u,fun _ => ⟨hu.le,hI,?_⟩⟩
      intro v hv
      have hh := hmin (volumeShell (Space n) v (v+1)) (volumeShell_measurable _ _ _)
        (shell_volume_eq_unitBallVolume n hv)
      rw [normalized_shell_pairEvariance_eq n hv,← hI] at hh
      have hvv : 0≤actualShellVariance n v := by
        let μ := volumeShellMeasure (Space n) v (v+1)
        have hμ := volumeShellMeasure_one_centered (Space n) hv
        let _ := hμ.probability
        change 0≤pairVariance μ
        exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)
      exact (ENNReal.ofReal_le_ofReal_iff hvv).mp hh
    · exact ⟨0,fun h => (hn h).elim⟩
  choose u hu using hex
  have he : ∀ᶠ n : ℕ in atTop, 5≤n+1 := (eventually_ge_atTop (4:ℕ)).mono (fun _ h => by omega)
  have hmin : ∀ᶠ n : ℕ in atTop, 0≤u n ∧ ∀ v≥0, actualShellVariance n (u n)≤actualShellVariance n v :=
    he.mono fun n hn => ⟨(hu n hn).1,(hu n hn).2.2⟩
  obtain ⟨C,hC,hB⟩ := shell_minimizer_third_value_of_expansion u hr hroot hK hmin hExp
  refine ⟨C,hC,?_⟩
  have hc := (actualHighDimCoefficient_root_value hr hroot).2.2
  filter_upwards [he,hB] with n hn h
  dsimp only
  rw [← (hu n hn).2.1]
  rw [hc] at h
  unfold rootThirdCoefficient
  let d : ℝ := (n:ℝ)+1
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hE : 1/(2*d)+(r^2-Real.log (2*Real.sinh r)-5/16)/d^2+
      actualHighDimThirdCoefficient (volumeParameter r)/d^3 =
      (1/d)/2+(1/d)^2*(r^2-Real.log (2*Real.sinh r)-5/16)+
        (1/d)^3*actualHighDimThirdCoefficient (volumeParameter r) := by
    field_simp [hd]
  have hR : C/d^4=C*(1/d)^4 := by field_simp [hd]
  change |actualShellVariance n (u n)-(1/(2*d)+(r^2-Real.log (2*Real.sinh r)-5/16)/d^2+
    actualHighDimThirdCoefficient (volumeParameter r)/d^3)|≤C/d^4 at h
  rw [hE,hR] at h
  exact h

/-- Conditional global arbitrary-volume result (including measurable sets
with infinite second moment), with the same normalized fourth-order error. -/
theorem arbitrary_volume_borel_optimal_third_of_expansion {r K : ℝ}
    (hr : 0<r) (hroot : zcoth r=3/2) (hK : 0<K)
    (hExp : ∀ᶠ n : ℕ in atTop, ∀ v∈Icc (volumeParameter r/2) (2*volumeParameter r),
      |actualShellVariance n v-(1/(2*((n:ℝ)+1))+actualHighDimCoefficient v/((n:ℝ)+1)^2+
        actualHighDimThirdCoefficient v/((n:ℝ)+1)^3)|≤K/((n:ℝ)+1)^4) :
    ∃ C>0, ∃ N : ℕ, ∀ n≥N, ∀ (v : ℝ≥0∞), v≠0 → v≠∞ → ∃ u>0,
      let ρ := volumeScaleRadius n v
      let d := Module.finrank ℝ (Space n)
      let S := volumeShell (Space n) (ρ^d*u) (ρ^d*(u+1))
      let V := pairEvariance (uniformOn v S)
      let t : ℝ := 1/((n:ℝ)+1)
      0<ρ ∧ 0<ρ^d*u ∧ ρ^d*u<ρ^d*(u+1) ∧
      MeasurableSet S ∧ (volume : Measure (Space n)) S=v ∧ V≠∞ ∧
      (∀ T : Set (Space n), MeasurableSet T → (volume : Measure (Space n)) T=v →
        V≤pairEvariance (uniformOn v T)) ∧
      |V.toReal-ρ^2*(t/2+t^2*(r^2-Real.log (2*Real.sinh r)-5/16)+t^3*rootThirdCoefficient r)|≤C*ρ^2*t^4 := by
  obtain ⟨C,hC,hEv⟩ := shell_inf_third_value_of_expansion hr hroot hK hExp
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEv
  refine ⟨C,hC,max N 4,?_⟩
  intro n hn v hv hvt
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hn4 : 4≤n := (le_max_right _ _).trans hn
  obtain ⟨u,hu,hInf,hρ,hS,hvol,he,hmin⟩ :=
    arbitrary_volume_borel_optimum_eq_scaled_shellInf (n:=n) (by omega) v hv hvt
  let ρ := volumeScaleRadius n v
  let d := Module.finrank ℝ (Space n)
  have heS := dilate_volumeShell n hρ u (u+1)
  rw [heS] at hS hvol he hmin
  have hnn : 0 ≤ shellVarianceInf n := by
    rw [← hInf]
    let μ := volumeShellMeasure (Space n) u (u+1)
    have hμ := volumeShellMeasure_one_centered (Space n) hu.le
    let _ := hμ.probability
    change 0≤pairVariance μ
    exact pairVariance_nonneg μ ((second_iff_pair_second μ).mp hμ.h₂)
  refine ⟨u,hu,hρ,mul_pos (pow_pos hρ _) hu,?_,hS,hvol,?_,hmin,?_⟩
  · exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hρ _)
  · rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg ρ),ENNReal.toReal_ofReal hnn,
      ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    have hb := hN n hnN
    calc
      _ ≤ ρ^2*(C*(1/((n:ℝ)+1))^4) := mul_le_mul_of_nonneg_left hb (sq_nonneg ρ)
      _ = _ := by ring

#print axioms shell_inf_third_value_of_expansion
#print axioms arbitrary_volume_borel_optimal_third_of_expansion
end VarianceRadialError
