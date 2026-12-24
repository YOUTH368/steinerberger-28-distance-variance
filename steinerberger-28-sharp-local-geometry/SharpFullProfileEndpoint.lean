/- SPDX-License-Identifier: MIT -/
import SharpAsymptoticFullProfile
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The two explicit limiting profile formulas match exactly on the
calibration sphere. The normalized slope is (1+T²/2)/T. -/
theorem calibrated_full_profile_join (e:E) (he:‖e‖=1) (hd:2≤Module.finrank ℝ E) :
    let T := calibratedRadius (Module.finrank ℝ E:ℝ)
    let m := Module.finrank ℝ (ℝ∙e)ᗮ
    T^2/2=ConeCalibration.b (m:ℝ) ∧
      (∀ x:(ℝ∙e)ᗮ, ‖x‖=T →
        calibratedTopProfile m T x= -‖x‖^2/2) ∧
      (∀ x:(ℝ∙e)ᗮ, calibratedTopProfile m T x =
        1-((1+T^2/2)/T)*‖x‖) := by
  dsimp only
  let d : ℝ := Module.finrank ℝ E
  let m := Module.finrank ℝ (ℝ∙e)ᗮ
  let T := calibratedRadius d
  have hd0 : 0<d := by dsimp [d]; exact_mod_cast (show 0<Module.finrank ℝ E by omega)
  have hT : 0<T := by unfold T calibratedRadius; positivity
  have hT2 : T^2=2*(d+2)/d := Real.sq_sqrt (by positivity)
  have he0 : e≠0 := by intro h; simp [h] at he
  have hLdim : Module.finrank ℝ (ℝ∙e)=1 := finrank_span_singleton he0
  have hadd : m+1=Module.finrank ℝ E := by
    have h := (ℝ∙e).finrank_add_finrank_orthogonal
    dsimp [m]
    omega
  have hmc : (m:ℝ)+1=d := by dsimp [d]; exact_mod_cast hadd
  have hcal : T^2/2=ConeCalibration.b (m:ℝ) := by
    rw [hT2]
    unfold ConeCalibration.b
    have hm3 : (m:ℝ)+3=d+2 := by linarith
    rw [hmc,hm3]
    ring
  refine ⟨hcal,?_,?_⟩
  · intro x hx
    unfold calibratedTopProfile
    rw [hx,div_self hT.ne',mul_one,←hcal]
    ring
  · intro x
    unfold calibratedTopProfile
    rw [←hcal]
    ring
end OutwardTopGraph

namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Full locally uniform blow-up rigidity with no supplied outward axis
family: actual attaining axes are constructed, and all fixed bounded
transverse disks converge to the single explicit piecewise profile. -/
theorem asymptotic_optimal_full_profile_rigidity
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀))) :
    ∃ e:ι→E, ∃ he:∀ i,‖e i‖=1,
      (∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i)) ∧
      ∀ R:ℝ, ∀ ε:ℝ,0<ε → ∀ᶠ i in l,
        ∀ x:(ℝ∙e i)ᗮ, ‖x‖≤R →
          |normalizedTopHeight (axisProductBody (closure (K i)) (e i) (he i))
            (unitHausdorff (K i)) x-calibratedFullTopProfile (e i) x|<ε := by
  obtain ⟨e,he,hApex,_⟩ := asymptotic_optimal_profile_rigidity e₀ he₀ hd K hAdm hPos hH hRatio
  refine ⟨e,he,hApex,?_⟩
  intro R ε hε
  let T := calibratedRadius (Module.finrank ℝ E:ℝ)
  have H := asymptotic_optimal_full_profile_locally_uniform e₀ he₀ hd K hAdm hPos hH hRatio
    e he hApex (max T R) (le_max_left _ _) ε hε
  filter_upwards [H] with i hi
  intro x hx
  exact hi x (hx.trans (le_max_right _ _))

end SharpMomentGeometry
#print axioms OutwardTopGraph.calibrated_full_profile_join
#print axioms SharpMomentGeometry.asymptotic_optimal_full_profile_rigidity
