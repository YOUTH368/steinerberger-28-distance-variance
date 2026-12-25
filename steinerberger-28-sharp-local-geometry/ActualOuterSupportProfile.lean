/- SPDX-License-Identifier: MIT -/
import OuterSupportProfile
import ActualUniformSupportSlack
import ActualSymmetricUniformSupportSlack
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem asymptotic_optimal_uniformOuterSupport
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R ε:ℝ) (hR:0≤R) (hε:0<ε) :
    ∀ᶠ i in l,∀ z:E,‖z‖≤R →
      |(bodyOuterSupport (closure (K i)) (unitHausdorff (K i)•z)-1)/unitHausdorff (K i)
        - max ‖z‖ (1-⟪e i,z⟫_ℝ)|≤ε := by
  obtain ⟨hC,_,_,haw,hmax⟩ :=
    actual_sharp_support_localization_budget e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  let η : ℝ := ε/2
  let ρ : ℝ := min (1/2) (ε/(8*(R+1)))
  have hη : 0<η := by dsimp [η]; positivity
  have hρ : 0<ρ := lt_min (by norm_num) (by positivity)
  have hρsmall : ρ≤1/2 := min_le_left _ _
  have hρR : ρ*(8*(R+1))≤ε := by
    apply (le_div_iff₀ (by positivity : 0<8*(R+1))).mp
    exact min_le_right _ _
  filter_upwards [hC,hPos,hApex,hmax,haw ρ η hρ hη] with i hc hp hap hm ha
  intro z hz
  have hpeak := bodySupport_lower_of_radial (closure (K i)) hc.1 hc.2.2 (e i) (he i)
    (1+unitHausdorff (K i)) hap
  have h := outerSupport_single_tip_error (closure (K i)) hc.1 hc.2.2 hd (e i) z (he i)
    hp hη.le hρ hρsmall hR hz hm ha hpeak
  exact h.trans (by dsimp [η]; nlinarith only [hρR,hρ.le])

theorem symmetric_asymptotic_optimal_uniformOuterSupport
    (e₀:E) (he₀:‖e₀‖=1) (hd:2≤Module.finrank ℝ E)
    {ι:Type*} {l:Filter ι} (K:ι→Set E)
    (hAdm:∀ᶠ i in l,unitAdmissible (K i))
    (hSym:∀ᶠ i in l,originSymmetric (K i))
    (hPos:∀ᶠ i in l,0<unitHausdorff (K i))
    (hH:Tendsto (fun i=>unitHausdorff (K i)) l (𝓝 0))
    (hRatio:Tendsto (fun i=>unitVarianceRatio (K i)) l (𝓝 (2*sharpUnitCoefficient e₀)))
    (e:ι→E) (he:∀ i,‖e i‖=1)
    (hApex:∀ᶠ i in l,(1+unitHausdorff (K i))•e i∈closure (K i))
    (R ε:ℝ) (hR:0≤R) (hε:0<ε) :
    ∀ᶠ i in l,∀ z:E,‖z‖≤R →
      |(bodyOuterSupport (closure (K i)) (unitHausdorff (K i)•z)-1)/unitHausdorff (K i)
        - max ‖z‖ (1+|⟪e i,z⟫_ℝ|)|≤ε := by
  let η : ℝ := ε/2
  let ρ : ℝ := min (1/2) (ε/(8*(R+1)))
  have hη : 0<η := by dsimp [η]; positivity
  have hρ : 0<ρ := lt_min (by norm_num) (by positivity)
  have hρsmall : ρ≤1/2 := min_le_left _ _
  have hρR : ρ*(8*(R+1))≤ε := by
    apply (le_div_iff₀ (by positivity : 0<8*(R+1))).mp
    exact min_le_right _ _
  have hAway := symmetric_asymptotic_optimal_support_away_uniform e₀ he₀ hd K
    hAdm hSym hPos hH hRatio e he hApex ρ η hρ hη
  filter_upwards [hAdm,hSym,hPos,hApex,hAway] with i ha hs hp hap haw
  let C := closure (K i)
  let h := unitHausdorff (K i)
  obtain ⟨hc,_,_,ho⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : C.Nonempty := ⟨_,hap⟩
  have hsymC := originSymmetric_closure (K i) hs
  have hmax : ∀ u:E,‖u‖=1 → bodySupport C u≤1+h := by
    intro u hu
    apply bodySupport_le_of_forall C hc hne
    intro y hy
    have hi := real_inner_le_norm u y
    rw [hu,one_mul] at hi
    exact hi.trans (by simpa [mem_closedBall,dist_zero_right] using ho hy)
  have haw' : ∀ v:E,‖v‖=1 → ρ≤‖v-e i‖ → ρ≤‖v+e i‖ →
      1-η*h≤bodySupport C v ∧ bodySupport C v≤1+η*h := by
    intro v hv hv₁ hv₂
    have hv' : ρ≤min ‖e i-v‖ ‖(-e i)-v‖ := by
      apply le_min
      · rwa [norm_sub_rev]
      · rw [show (-e i)-v= -(v+e i) by abel,norm_neg]
        exact hv₂
    have hs' := haw v hv hv'
    rw [abs_le] at hs'
    exact ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
  have hpeak := bodySupport_lower_of_radial C hc hne (e i) (he i) (1+h) hap
  have hapNeg : (1+h)•(-e i)∈C := by
    rw [smul_neg]
    exact hsymC _ hap
  have hpeakNeg := bodySupport_lower_of_radial C hc hne (-e i) (by simpa using he i) (1+h) hapNeg
  intro z hz
  have hErr := outerSupport_two_tip_error C hc hne hd (e i) z (he i) hp hη.le hρ hρsmall hR hz hmax haw' hpeak hpeakNeg
  exact hErr.trans (by dsimp [η]; nlinarith only [hρR,hρ.le])

#print axioms asymptotic_optimal_uniformOuterSupport
#print axioms symmetric_asymptotic_optimal_uniformOuterSupport
end SharpMomentGeometry
