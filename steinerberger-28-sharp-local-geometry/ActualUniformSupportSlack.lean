/- SPDX-License-Identifier: MIT -/
import UniformSupportSlack
import ActualFreeInballRadius
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform on bounded scaled centers: the limiting one-apex inball
slack profile is the maximum of the spherical and one-tip contributions. -/
theorem asymptotic_optimal_uniformSupportSlack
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
      |(1-bodySupportSlack (closure (K i)) (unitHausdorff (K i)•z))/unitHausdorff (K i)
        - max ‖z‖ (dimensionNegativeDepth E+⟪e i,z⟫_ℝ)|≤ε := by
  obtain ⟨hC,hmin,hup,haw,_⟩ :=
    actual_sharp_support_localization_budget e₀ he₀ hd K hAdm hPos hH hRatio e he hApex
  let η : ℝ := ε/2
  let ρ : ℝ := min (1/2) (ε/(8*(R+1)))
  let σ := min η ρ
  have hη : 0<η := by dsimp [η]; positivity
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hσ : 0<σ := lt_min hη hρ
  have hρsmall : ρ≤1/2 := min_le_left _ _
  have hσρ : σ≤ρ := min_le_right _ _
  have hση : σ≤η := min_le_left _ _
  have hρR : ρ*(8*(R+1))≤ε := by
    apply (le_div_iff₀ (by positivity : 0<8*(R+1))).mp
    exact min_le_right _ _
  filter_upwards [hC,hPos,hmin η hη,hup σ hσ,haw ρ η hρ hη] with i hc hp hm hu ha
  intro z hz
  have hUp : ∃ u:E,‖u‖=1 ∧ ‖u-e i‖≤ρ ∧ bodySupport (closure (K i)) u≤1-(dimensionNegativeDepth E-η)*unitHausdorff (K i) := by
    obtain ⟨u,hn,hclose,hs⟩ := hu
    refine ⟨u,hn,hclose.trans hσρ,?_⟩
    have hmul := mul_le_mul_of_nonneg_right hση hp.le
    linarith
  have h := supportSlack_single_tip_error (closure (K i)) hc.1 hc.2.2 hd (e i) z (he i)
    hp hη.le hρ hρsmall hR hz hm hUp ha
  exact h.trans (by dsimp [η]; nlinarith only [hρR,hρ.le])
end SharpMomentGeometry
#print axioms SharpMomentGeometry.asymptotic_optimal_uniformSupportSlack
