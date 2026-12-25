/- SPDX-License-Identifier: MIT -/
import NegativeRadialProjectedInner
import NegativeRadialProjectedOuter
import NegativeRadialUnitAnnulus
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace SharpMomentGeometry
open OutwardTopGraph ConvexDistancePolar
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual inward-deficiency directions of the positively oriented
hemisphere, expressed in genuine rescaled transverse coordinates.
Strict radial non-membership avoids ambiguity on the closed boundary. -/
def projectedNegativeRadialSet (C:Set E) (e:E) (he:‖e‖=1) (h τ:ℝ) : Set (ℝ∙e)ᗮ :=
  {y | ∃ f:E, ‖f‖=1 ∧ 0≤⟪f,e⟫_ℝ ∧ (1-τ*h)•f∉C ∧
    y=(Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2}

def localNegativeTopSet (C:Set E) (e:E) (he:‖e‖=1) (h R τ:ℝ) : Set (ℝ∙e)ᗮ :=
  {x | ‖x‖≤R ∧ (‖axisTopPoint C e he h x‖^2-1)/(2*h)≤-τ}

theorem negative_proj_norm_le_chord (e f:E) (he:‖e‖=1) {h R:ℝ}
    (hh:0<h) (hChord:‖e-f‖≤R*Real.sqrt h) :
    ‖(Real.sqrt h)⁻¹•(canonicalAxisCoordinates e he f).2‖≤R := by
  let F := canonicalAxisCoordinates e he
  obtain ⟨_,hFe,hN⟩ := canonicalAxisCoordinates_data e he
  have htrans : ‖(F f).2‖≤‖e-f‖ := by
    have hn := hN (e-f)
    change (F (e-f)).1^2+‖(F (e-f)).2‖^2=‖e-f‖^2 at hn
    change F e=(1,0) at hFe
    rw [map_sub,hFe] at hn
    change (1-(F f).1)^2+‖0-(F f).2‖^2=‖e-f‖^2 at hn
    rw [zero_sub,norm_neg] at hn
    nlinarith [norm_nonneg (F f).2,norm_nonneg (e-f),sq_nonneg (1-(F f).1)]
  change ‖(Real.sqrt h)⁻¹•(F f).2‖≤R
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),←div_eq_inv_mul]
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hh)).2 (htrans.trans hChord)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem projective_chord_eq_oriented (e f:E) (he:‖e‖=1) (hf:‖f‖=1)
    (hdot:0≤⟪f,e⟫_ℝ) : min ‖e-f‖ ‖(-e)-f‖=‖e-f‖ := by
  apply min_eq_left
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_neg,he,hf,inner_neg_left]
  linarith [show 0≤⟪e,f⟫_ℝ by rwa [real_inner_comm]]

/-- Every actual local negative level point projects to a genuine missing
direction up to O(h), as long as the body is admissible and h is small. -/
theorem local_negative_top_to_projected
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h τ R:ℝ} (hh:0<h) (hh2:h<1/2)
    (hτ:0<τ) (hτ1:τ≤1)
    (hi:closedBall (0:E) (1-h)⊆K) (ho:K⊆closedBall (0:E) (1+h))
    (hTop:∀ x:(ℝ∙e)ᗮ, ‖x‖≤R →
      axisTopPoint K e he h x∈K ∧ 0≤top (axisProductBody K e he) (Real.sqrt h•x)) :
    ∀ x∈localNegativeTopSet K e he h R τ,
      ∃ y∈projectedNegativeRadialSet K e he h τ, dist x y≤2*R*h := by
  intro x hx
  rcases hx with ⟨hx,hQ⟩
  obtain ⟨hMem,hT⟩ := hTop x hx
  obtain ⟨f,hf,hD,hM,hE⟩ := axis_top_missing_radial_direction K hc hcv e he hh hh2 hτ hτ1 hi ho x hx hMem hT hQ
  exact ⟨_,⟨f,hf,hD,hM,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact hE⟩

/-- Conversely, a globally localized genuine missing direction produces
a top graph negative level point with arbitrarily small fixed threshold
slack, and explicit O(h) transverse error. -/
theorem projected_negative_to_local_top
    (K:Set E) (hc:IsCompact K) (hcv:Convex ℝ K)
    (e:E) (he:‖e‖=1) {h τ R η:ℝ} (hh:0<h) (hh2:h<1/2)
    (hτ:0<τ) (hτ1:τ≤1) (_hη:0<η)
    (hi:closedBall (0:E) (1-h)⊆K)
    (hSmall:Real.sqrt h*R≤1-h) (hErr:τ^2*h/2≤η)
    (hBound:∀ y∈projectedNegativeRadialSet K e he h τ, ‖y‖≤R) :
    ∀ y∈projectedNegativeRadialSet K e he h τ,
      ∃ x∈localNegativeTopSet K e he h R (τ-η), dist y x≤R*h := by
  intro y hy
  have hyR := hBound y hy
  obtain ⟨f,hf,hdot,hm,hyEq⟩ := hy
  subst y
  obtain ⟨hx,hxy,hQ⟩ := missing_radial_direction_axis_top K hc hcv e he hh hh2 hτ hτ1 hi f hf hdot hm hSmall hyR
  refine ⟨_,⟨hx,?_⟩,?_⟩
  · linarith
  · rw [dist_comm,dist_eq_norm]; exact hxy

#print axioms negative_proj_norm_le_chord
#print axioms projective_chord_eq_oriented
#print axioms local_negative_top_to_projected
#print axioms projected_negative_to_local_top
end SharpMomentGeometry
