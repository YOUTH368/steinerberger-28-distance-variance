/- SPDX-License-Identifier: MIT -/
import SymmetricAxialBalanceGeometry
import OutwardConeWitnessAnnulus
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped Topology InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rounded_transverse_flip (A : ℝ) (z : ℝ) (y : E)
    (h : (z,y) ∈ roundedBody A) : (z,-y) ∈ roundedBody A := by
  let F : (ℝ × E) →ₗ[ℝ] (ℝ × E) := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have hcv : Convex ℝ (F ⁻¹' roundedBody A) :=
    (convex_convexHull ℝ _).linear_preimage F
  have hsub : insert (A,(0:E)) (ballSquared 1) ⊆ F ⁻¹' roundedBody A := by
    rintro p (rfl | hp)
    · change (A,-(0:E)) ∈ roundedBody A
      rw [neg_zero]
      exact apex_mem_rounded A
    · apply ball_subset_rounded A
      change p.1^2+‖-p.2‖^2≤1^2
      rw [norm_neg]
      exact hp
  exact convexHull_min hsub hcv h

omit [FiniteDimensional ℝ E] in
theorem coneWitness_transverse_flip (a q A z : ℝ) (y : E)
    (h : (z,y) ∈ coneWitnessBody a q A) : (z,-y) ∈ coneWitnessBody a q A := by
  refine ⟨rounded_transverse_flip A z y h.1, ?_⟩
  change z+q*‖-y‖≤a
  rw [norm_neg]
  exact h.2

omit [FiniteDimensional ℝ E] in
theorem coneWitness_zero_fiber (a q A : ℝ) (hq : 0≤q) (hqa:q≤a)
    (p : ℝ × E) (hp : p ∈ coneWitnessBody a q A) : (0,p.2) ∈ coneWitnessBody a q A := by
  have hy := rounded_horizontal_norm_le hp.1
  refine ⟨ball_subset_rounded A ?_,?_⟩
  · change (0:ℝ)^2+‖p.2‖^2≤(1:ℝ)^2
    simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
  · change 0+q*‖p.2‖≤a
    linarith [mul_le_mul_of_nonneg_left hy hq]

omit [FiniteDimensional ℝ E] in
theorem coneWitness_nonpos_eq_ball (a q A : ℝ) (hq : 0≤q) (hqa:q≤a) (hA:0<A)
    (p : ℝ × E) (hp : p.1≤0) : p ∈ coneWitnessBody a q A ↔ p ∈ ballSquared 1 := by
  rcases p with ⟨z,y⟩
  change z≤0 at hp
  constructor
  · intro H
    have hy := rounded_horizontal_norm_le H.1
    change z^2+‖y‖^2≤(1:ℝ)^2
    by_cases hy1 : ‖y‖<1
    · have hz := (coneWitness_bottom hq hqa hA.le y hy1).2 z H
      let s := Real.sqrt (1-‖y‖^2)
      have hs : 0≤s := Real.sqrt_nonneg _
      have hs2 : s^2+‖y‖^2=1 := by
        unfold s
        rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]
        ring
      change -s≤z at hz
      nlinarith [mul_nonneg (show 0≤s+z by linarith) (show 0≤s-z by linarith)]
    · have hye := le_antisymm hy (le_of_not_gt hy1)
      have hz := rounded_boundary_vertical_zero hA hye H.1
      rw [hz,hye]
      norm_num
  · intro H
    have hy : ‖y‖≤1 := by
      change z^2+‖y‖^2≤(1:ℝ)^2 at H
      nlinarith [sq_nonneg z]
    refine ⟨ball_subset_rounded A H,?_⟩
    change z+q*‖y‖≤a
    linarith [mul_le_mul_of_nonneg_left hy hq]

def symmetricConeWitness (c h : ℝ) : Set (ℝ × E) :=
  axialBalancedBody (calibratedConeWitness c h)

theorem eventually_symmetricConeWitness_geometry {c:ℝ} (hc:0<c) (hc2:2<c^2) (hc4:c^2≤4) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let K := symmetricConeWitness (E:=E) c h
    IsCompact K ∧ Convex ℝ K ∧ (∀ p∈K,-p∈K) ∧
    ballSquared (1-h)⊆K ∧ K⊆ballSquared (1+h) ∧ (1+h,(0:E))∈K := by
  have hp : ∀ᶠ h:ℝ in 𝓝[>] (0:ℝ),0<h := self_mem_nhdsWithin
  filter_upwards [hp,eventually_cone_parameters hc hc2,eventually_calibrated_witness (E:=E) hc hc2,
    eventually_cone_witness_annulus (E:=E) hc hc2 hc4] with h hh hpar hw ha
  dsimp only at hpar hw ha ⊢
  let K := calibratedConeWitness (E:=E) c h
  rcases hpar with ⟨_,_,_,_,hq,hqa,_,_⟩
  have hzero : ∀ p∈K,(0,p.2)∈K := fun p hp=>coneWitness_zero_fiber _ _ _ hq hqa p hp
  have hflip : ∀ z:ℝ,∀ y:E,(z,y)∈K→(z,-y)∈K :=
    fun z y hy=>coneWitness_transverse_flip _ _ _ z y hy
  have hann := axialBalancedBody_ball_bounds K ha.1 ha.2
  refine ⟨compact_axialBalancedBody K hw.1 (by linarith : 0≤1+h) ha.2,
    convex_axialBalancedBody K hw.2.1 hzero,axialBalancedBody_neg_mem K hflip,hann.1,hann.2,?_⟩
  apply (axialBalancedBody_mem_of_nonneg K _ (by change 0≤1+h; linarith)).2
  exact hw.2.2.1
end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_symmetricConeWitness_geometry
#print axioms OutwardTopGraph.coneWitness_nonpos_eq_ball
