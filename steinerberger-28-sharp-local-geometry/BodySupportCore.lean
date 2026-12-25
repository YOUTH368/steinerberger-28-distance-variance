/- SPDX-License-Identifier: MIT -/
import InwardRadialSeparation
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace NNReal Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of an actual compact convex body; the ambient direction
need not have unit norm. -/
def bodySupport (C : Set E) (u : E) : ℝ := sSup ((fun z => ⟪u,z⟫_ℝ) '' C)

theorem bodySupport_attains (C : Set E) (hc : IsCompact C) (hne : C.Nonempty) (u : E) :
    ∃ z ∈ C, bodySupport C u = ⟪u,z⟫_ℝ ∧ ∀ y ∈ C, ⟪u,y⟫_ℝ ≤ bodySupport C u := by
  obtain ⟨z,hz,hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun z : E => ⟪u,z⟫_ℝ) C by fun_prop)
  have hg : IsGreatest ((fun z : E => ⟪u,z⟫_ℝ) '' C) ⟪u,z⟫_ℝ := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  refine ⟨z,hz,hg.csSup_eq,?_⟩
  intro y hy
  rw [bodySupport,hg.csSup_eq]
  exact hmax hy

theorem le_bodySupport (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    (u : E) {z : E} (hz : z ∈ C) : ⟪u,z⟫_ℝ ≤ bodySupport C u := by
  obtain ⟨_,_,_,hs⟩ := bodySupport_attains C hc hne u
  exact hs _ hz

theorem bodySupport_le_of_forall (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    (u : E) (b : ℝ) (hb : ∀ z ∈ C, ⟪u,z⟫_ℝ ≤ b) : bodySupport C u ≤ b := by
  obtain ⟨z,hz,he,_⟩ := bodySupport_attains C hc hne u
  rw [he]
  exact hb z hz

theorem bodySupport_sub_le (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    {R : ℝ} (hR : ∀ z∈C, ‖z‖≤R) (u v : E) :
    bodySupport C u - bodySupport C v ≤ R*‖u-v‖ := by
  obtain ⟨z,hz,he,_⟩ := bodySupport_attains C hc hne u
  rw [he]
  calc
    _ ≤ ⟪u,z⟫_ℝ - ⟪v,z⟫_ℝ := sub_le_sub_left (le_bodySupport C hc hne v hz) _
    _ = ⟪u-v,z⟫_ℝ := (inner_sub_left _ _ _).symm
    _ ≤ ‖u-v‖*‖z‖ := real_inner_le_norm _ _
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hR z hz) (norm_nonneg _)

theorem bodySupport_lipschitz (C : Set E) (hc : IsCompact C) (hne : C.Nonempty)
    (R : ℝ≥0) (hR : ∀ z ∈ C, ‖z‖≤R) : LipschitzWith R (bodySupport C) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  constructor
  · have h := bodySupport_sub_le C hc hne hR v u
    rw [norm_sub_rev] at h
    linarith
  · exact bodySupport_sub_le C hc hne hR u v

/-- Support slack is the exact ball-containment criterion, for closed
compact convex C and all centers, not merely origin centers. -/
theorem closedBall_subset_iff_bodySupport (C : Set E) (hc : IsCompact C)
    (hcv : Convex ℝ C) (hne : C.Nonempty) (x : E) {r : ℝ} (hr : 0≤r) :
    closedBall x r ⊆ C ↔ ∀ u : E, ‖u‖=1 → r+⟪u,x⟫_ℝ ≤ bodySupport C u := by
  constructor
  · intro h u hu
    have hin : x+r•u ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg hr,hu,mul_one]
    have hh := le_bodySupport C hc hne u (h hin)
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hh
    linarith
  · intro h y hy
    by_contra hyn
    have hyPos := (hc.isClosed.notMem_iff_infDist_pos hne).mp hyn
    obtain ⟨u,hu,hs⟩ := projection_support_inner_deficit C hc hcv hne y hyPos
    have hSupport := bodySupport_le_of_forall C hc hne u _ hs
    have huY : ⟪u,y-x⟫_ℝ ≤ r := by
      have hi := real_inner_le_norm u (y-x)
      rw [hu,one_mul] at hi
      exact hi.trans (by simpa only [mem_closedBall,dist_eq_norm] using hy)
    rw [inner_sub_right] at huY
    linarith [h u hu]

#print axioms bodySupport_attains
#print axioms bodySupport_lipschitz
#print axioms closedBall_subset_iff_bodySupport
end SharpMomentGeometry
