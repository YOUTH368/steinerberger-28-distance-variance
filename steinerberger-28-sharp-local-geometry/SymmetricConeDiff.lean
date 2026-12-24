/- SPDX-License-Identifier: MIT -/
import SymmetricConeActualGeometry
import OutwardConeWitnessMomentFubini
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def symmetricWitnessDiff (c h:ℝ) : Set (ℝ×E) :=
  (symmetricConeWitness c h\ballSquared 1)∪(ballSquared 1\symmetricConeWitness c h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ballSquared_neg_mem_iff (r : ℝ) (p:ℝ×E) : -p∈ballSquared r ↔ p∈ballSquared r := by
  change (-p.1)^2+‖-p.2‖^2≤r^2 ↔ p.1^2+‖p.2‖^2≤r^2
  rw [neg_sq,norm_neg]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem axialBalancedBody_neg_mem_iff (K:Set (ℝ×E))
    (hf:∀ z:ℝ,∀ y:E,(z,y)∈K→(z,-y)∈K) (p:ℝ×E) :
    -p∈axialBalancedBody K ↔ p∈axialBalancedBody K := by
  constructor
  · intro h
    simpa only [neg_neg] using axialBalancedBody_neg_mem K hf (-p) h
  · exact axialBalancedBody_neg_mem K hf p

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual mirrored body's entire difference from the ball consists of
the original cone discrepancy and its disjoint antipodal image. -/
theorem eventually_symmetricWitnessDiff_union {c:ℝ} (hc:0<c) (hc2:2<c^2) :
    ∀ᶠ h:ℝ in 𝓝[>] 0,
    let S := witnessDiff (E:=E) c h
    let N := (fun p:ℝ×E=> -p) ⁻¹' S
    symmetricWitnessDiff (E:=E) c h=S∪N ∧ Disjoint S N := by
  filter_upwards [eventually_cone_parameters hc hc2] with h H
  dsimp only at H ⊢
  rcases H with ⟨_,_,hS,_,hq,hqa,_,_⟩
  let K := calibratedConeWitness (E:=E) c h
  let L := symmetricConeWitness (E:=E) c h
  let B := ballSquared (E:=E) 1
  let S := witnessDiff (E:=E) c h
  let T := symmetricWitnessDiff (E:=E) c h
  have hnonpos (p:ℝ×E) (hp:p.1≤0) : p∈K↔p∈B :=
    coneWitness_nonpos_eq_ball _ _ _ hq hqa (inv_pos.mpr hS) p hp
  have hpos (p:ℝ×E) (hp:0≤p.1) : p∈L↔p∈K :=
    axialBalancedBody_mem_of_nonneg K p hp
  have hflip : ∀ p:ℝ×E,-p∈L ↔ p∈L :=
    axialBalancedBody_neg_mem_iff K (fun z y hy=>coneWitness_transverse_flip _ _ _ z y hy)
  have hnone (p:ℝ×E) (hp:p.1≤0) : p∉S := by
    change ¬(p∈K\B ∪ B\K)
    simp only [mem_union,Set.mem_sdiff,hnonpos p hp]
    tauto
  have hsame (p:ℝ×E) (hp:0≤p.1) : p∈T ↔ p∈S := by
    change (p∈L\B ∪ B\L) ↔ _
    change _ ↔ (p∈K\B ∪ B\K)
    simp only [mem_union,Set.mem_sdiff,hpos p hp]
  have hTneg (p:ℝ×E) : -p∈T ↔ p∈T := by
    change (-p∈L\B ∪ B\L) ↔ (p∈L\B ∪ B\L)
    simp only [mem_union,Set.mem_sdiff,hflip p,(show -p∈B↔p∈B from ballSquared_neg_mem_iff 1 p)]
  constructor
  · ext p
    change p∈T ↔ p∈S ∨ -p∈S
    by_cases hp:0≤p.1
    · rw [hsame p hp]
      have hh : -p∉S := hnone (-p) (by change -p.1≤0; linarith)
      simp only [hh,or_false]
    · have hh : p∉S := hnone p (le_of_not_ge hp)
      rw [←hTneg p,hsame (-p) (by change 0≤-p.1; linarith)]
      simp only [hh,false_or]
  · rw [Set.disjoint_left]
    intro p hp hn
    change -p∈S at hn
    by_cases hpos:0≤p.1
    · exact hnone (-p) (by change -p.1≤0; linarith) hn
    · exact hnone p (le_of_not_ge hpos) hp
end OutwardTopGraph
#print axioms OutwardTopGraph.eventually_symmetricWitnessDiff_union
