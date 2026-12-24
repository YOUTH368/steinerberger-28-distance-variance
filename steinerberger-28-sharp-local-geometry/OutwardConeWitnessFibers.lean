/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessSlice
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology Interval
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A convex vertical slice containing its proposed lower endpoint is exactly
the closed interval between that endpoint and the attained upper graph. -/
theorem fiber_interval (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    (y:E) (b:ℝ) (hb:(b,y)∈K) (hlow:∀ z:ℝ,(z,y)∈K→b≤z) (z:ℝ):
    (z,y)∈K ↔ b≤z ∧ z≤top K y := by
  constructor
  · intro hz
    exact ⟨hlow z hz,le_top_of_mem K hc hz⟩
  · intro hz
    by_cases he : top K y=b
    · have hz' : z=b := by linarith only [hz.1,hz.2,he]
      rwa [hz']
    have hden : 0<top K y-b := by
      have ht := le_top_of_mem K hc hb
      exact sub_pos.mpr (lt_of_le_of_ne ht (Ne.symm he))
    let t := (z-b)/(top K y-b)
    have ht : 0≤t := div_nonneg (sub_nonneg.mpr hz.1) hden.le
    have ht1 : t≤1 := (div_le_one hden).2 (by linarith only [hz.2])
    have hm := hcv hb (top_mem K hc y ⟨_,hb⟩) (sub_nonneg.mpr ht1) ht
      (show 1-t+t=1 by ring)
    have hEq : (1-t)•(b,y)+t•(top K y,y)=(z,y) := by
      change ((1-t)*b+t*top K y,(1-t)•y+t•y)=_
      rw [←add_smul,show 1-t+t=1 by ring,one_smul]
      congr 1
      unfold t
      field_simp
      ring
    rwa [hEq] at hm

/-- Actual symmetric difference on every open horizontal slice is exactly
the half-open interval between the sphere and cone top; no omitted lower
branch. On the outer annulus it is empty. -/
theorem eventually_cone_diff_fiber {c:ℝ} (hc:0<c) (hc2:2<c^2) :
    ∀ᶠ h:ℝ in 𝓝[>] 0, ∀ y:E, ‖y‖<1 →
    ∀ z:ℝ,
    let K := calibratedConeWitness (E:=E) c h
    let s := Real.sqrt (1-‖y‖^2)
    let a := top K y
    ((z,y)∈(K\ballSquared 1)∪(ballSquared 1\K)) ↔
      z∈Ioc (min s a) (max s a) := by
  filter_upwards [eventually_calibrated_witness (E:=E) hc hc2] with h Hw
  dsimp only at Hw
  intro y hy z
  dsimp only
  let K := calibratedConeWitness (E:=E) c h
  let s := Real.sqrt (1-‖y‖^2)
  let a := top K y
  obtain ⟨hb,hl⟩ := Hw.2.2.2.2.2 y hy
  have hK : (z,y)∈K ↔ -s≤z ∧ z≤a := fiber_interval K Hw.1 Hw.2.1 y (-s) hb hl z
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2+‖y‖^2=1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]
    ring
  have hB : (z,y)∈ballSquared (E:=E) 1 ↔ -s≤z ∧ z≤s := by
    change z^2+‖y‖^2≤(1:ℝ)^2 ↔ _
    constructor
    · intro hz
      constructor
      · by_contra! hn
        nlinarith only [hn,hz,hs2,hs0]
      · by_contra! hn
        nlinarith only [hn,hz,hs2,hs0]
    · rintro ⟨hl',hu'⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu') (by linarith only [hl'] : 0≤s+z),hs2]
  have hba : -s≤a := le_top_of_mem K Hw.1 hb
  change ((z,y)∈(K\ballSquared 1)∪(ballSquared 1\K)) ↔ z∈Ioc (min s a) (max s a)
  simp only [mem_union,Set.mem_sdiff,hK,hB,mem_Ioc]
  rcases le_total s a with hsa|has
  · rw [min_eq_left hsa,max_eq_right hsa]
    constructor
    · rintro (⟨⟨h₁,h₂⟩,hn⟩|⟨⟨h₁,h₂⟩,hn⟩)
      · exact ⟨lt_of_not_ge (fun hl=>hn ⟨h₁,hl⟩),h₂⟩
      · exact False.elim (hn ⟨h₁,h₂.trans hsa⟩)
    · rintro ⟨h₁,h₂⟩
      exact Or.inl ⟨⟨by linarith only [hs0,h₁],h₂⟩,fun hn=>not_le_of_gt h₁ hn.2⟩
  · rw [min_eq_right has,max_eq_left has]
    constructor
    · rintro (⟨⟨h₁,h₂⟩,hn⟩|⟨⟨h₁,h₂⟩,hn⟩)
      · exact False.elim (hn ⟨h₁,h₂.trans has⟩)
      · exact ⟨lt_of_not_ge (fun hl=>hn ⟨h₁,hl⟩),h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact Or.inr ⟨⟨hba.trans h₁.le,h₂⟩,fun hn=>not_le_of_gt h₁ hn.2⟩

end OutwardTopGraph
#print axioms OutwardTopGraph.fiber_interval
#print axioms OutwardTopGraph.eventually_cone_diff_fiber
