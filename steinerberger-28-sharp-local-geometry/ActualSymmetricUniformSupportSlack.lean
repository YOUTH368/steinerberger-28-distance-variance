/- SPDX-License-Identifier: MIT -/
import SymmetricUniformSupportSlack
import CenteredSupportDepth
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform on bounded scaled centers: the limiting two-apex inball
slack profile is the maximum of the spherical and two-tip contributions. -/
theorem symmetric_asymptotic_optimal_uniformSupportSlack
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
      |(1-bodySupportSlack (closure (K i)) (unitHausdorff (K i)•z))/unitHausdorff (K i)
        - max ‖z‖ (dimensionNegativeDepth E+|⟪e i,z⟫_ℝ|)|≤ε := by
  let η : ℝ := ε/2
  let ρ : ℝ := min (1/2) (ε/(8*(R+1)))
  let D := dimensionNegativeDepth E
  have hη : 0<η := by dsimp [η]; positivity
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρsmall : ρ≤1/2 := min_le_left _ _
  have hρR : ρ*(8*(R+1))≤ε := by
    apply (le_div_iff₀ (by positivity : 0<8*(R+1))).mp
    exact min_le_right _ _
  have hDepth := symmetric_asymptotic_optimal_centeredSupportSlack_depth_limit e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hHigh := hDepth.eventually (Iio_mem_nhds (show D<D+η by linarith))
  have hLow := hDepth.eventually (Ioi_mem_nhds (show D-η<D by linarith))
  have hProject := symmetric_asymptotic_optimal_support_min_projective_bound e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex
  have hSmall := ten_sqrt_eventually_small _ hPos hH ρ hρ
  have hAway := symmetric_asymptotic_optimal_support_away_uniform e₀ he₀ hd K hAdm hSym hPos hH hRatio e he hApex ρ η hρ hη
  filter_upwards [hAdm,hSym,hPos,hApex,hHigh,hLow,hProject,hSmall,hAway] with i ha hsym hp hap hhigh hlow hproj hsmall haw
  let C := closure (K i)
  let h := unitHausdorff (K i)
  obtain ⟨hc,_,_,_⟩ := unit_admissible_closure_annulus (K i) ha hp
  have hne : C.Nonempty := ⟨_,hap⟩
  have hsymC := originSymmetric_closure (K i) hsym
  have hEven (u:E) : bodySupport C (-u)=bodySupport C u := by
    apply le_antisymm
    · apply bodySupport_le_of_forall C hc hne
      intro y hy
      have h := le_bodySupport C hc hne u (hsymC y hy)
      simpa only [inner_neg_left,inner_neg_right] using h
    · apply bodySupport_le_of_forall C hc hne
      intro y hy
      have h := le_bodySupport C hc hne (-u) (hsymC y hy)
      simpa only [inner_neg_left,inner_neg_right,neg_neg] using h
  have hmin : ∀u:E,‖u‖=1 → 1-(D+η)*h≤bodySupport C u := by
    intro u hu
    have hb := (div_lt_iff₀ hp).mp hhigh
    have hs := bodySupportSlack_le C hc hne e₀ he₀ 0 u hu
    rw [inner_zero_right,sub_zero] at hs
    linarith
  obtain ⟨u,hu,heq⟩ := centeredSupportSlack_attains C hc hne e₀ he₀
  have hminval : bodySupport C u≤1-(D-η)*h := by
    have hb := (lt_div_iff₀ hp).mp hlow
    linarith
  have hminvalNeg : bodySupport C (-u)≤1-(D-η)*h := by rwa [hEven]
  have hpmin := (hproj u hu heq).trans hsmall.le
  have hUpDn : (∃ v:E,‖v‖=1 ∧ ‖v-e i‖≤ρ ∧ bodySupport C v≤1-(D-η)*h) ∧
                (∃ v:E,‖v‖=1 ∧ ‖v+e i‖≤ρ ∧ bodySupport C v≤1-(D-η)*h) := by
    rcases min_le_iff.mp hpmin with hpos|hneg
    · refine ⟨⟨u,hu,by rwa [norm_sub_rev],hminval⟩,
        ⟨-u,by simpa using hu,by rw [show -u+e i=e i-u by abel]; exact hpos,hminvalNeg⟩⟩
    · refine ⟨⟨-u,by simpa using hu,?_,hminvalNeg⟩,⟨u,hu,?_,hminval⟩⟩
      · rw [show -u-e i=(-e i)-u by abel]; exact hneg
      · rw [show u+e i= -((-e i)-u) by abel,norm_neg]
        exact hneg
  have haw' : ∀v:E,‖v‖=1 → ρ≤‖v-e i‖ → ρ≤‖v+e i‖ →
      1-η*h≤bodySupport C v ∧ bodySupport C v≤1+η*h := by
    intro v hv hv₁ hv₂
    have hv' : ρ≤min ‖e i-v‖ ‖(-e i)-v‖ := by
      apply le_min
      · rwa [norm_sub_rev]
      · rw [show (-e i)-v= -(v+e i) by abel,norm_neg]
        exact hv₂
    have hs := haw v hv hv'
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  intro z hz
  have hErr := supportSlack_two_tip_error C hc hne hd (e i) z (he i) hp hη.le hρ hρsmall hR hz hmin hUpDn.1 hUpDn.2 haw'
  exact hErr.trans (by dsimp [η]; nlinarith only [hρR,hρ.le])
end SharpMomentGeometry
#print axioms SharpMomentGeometry.symmetric_asymptotic_optimal_uniformSupportSlack
