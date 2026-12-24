/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessBody
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Reflect a compact upper graph to both axial directions using its
actual positive half, retaining the genuine transverse coordinates. -/
def axialBalancedBody (K:Set (ℝ×E)) : Set (ℝ×E) :=
  {p | (|p.1|,p.2)∈K}

omit [FiniteDimensional ℝ E] in
theorem convex_vertical_segment_from_zero (K:Set (ℝ×E)) (hcv:Convex ℝ K)
    {y:E} {z t:ℝ} (hzero:(0,y)∈K) (hz:(z,y)∈K) (ht:0≤t) (htz:t≤z) :
    (t,y)∈K := by
  by_cases he:z=0
  · have h : t=0 := by linarith
    rwa [h]
  · have hz0 : 0<z := lt_of_le_of_ne (ht.trans htz) (Ne.symm he)
    let a := t/z
    have ha : 0≤a := div_nonneg ht hz0.le
    have ha1 : a≤1 := (div_le_one hz0).2 htz
    have H := hcv hzero hz (sub_nonneg.mpr ha1) ha (show (1-a)+a=1 by ring)
    convert H using 1
    · ext
      · change t=(1-a)*0+a*z
        unfold a
        field_simp
        ring
      · change y=(1-a)•y+a•y
        rw [←add_smul,show (1-a)+a=1 by ring,one_smul]

omit [FiniteDimensional ℝ E] in
/-- The axial reflection operation preserves convexity whenever each
nonempty vertical fiber contains its zero-height point. -/
theorem convex_axialBalancedBody (K:Set (ℝ×E)) (hcv:Convex ℝ K)
    (hzero:∀ p∈K,(0,p.2)∈K) : Convex ℝ (axialBalancedBody K) := by
  intro x hx y hy a b ha hb hab
  change (|x.1|,x.2)∈K at hx
  change (|y.1|,y.2)∈K at hy
  change (|a*x.1+b*y.1|,a•x.2+b•y.2)∈K
  have htop := hcv hx hy ha hb hab
  change (a*|x.1|+b*|y.1|,a•x.2+b•y.2)∈K at htop
  have hbase := hzero _ htop
  change (0,a•x.2+b•y.2)∈K at hbase
  have hu : |a*x.1+b*y.1|≤a*|x.1|+b*|y.1| := by
    calc
      _≤|a*x.1|+|b*y.1| := abs_add_le _ _
      _=_ := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact convex_vertical_segment_from_zero K hcv hbase htop (abs_nonneg _) hu

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem axialBalancedBody_neg_mem (K:Set (ℝ×E))
    (hflip:∀ z:ℝ,∀ y:E,(z,y)∈K→(z,-y)∈K)
    (x:ℝ×E) (hx:x∈axialBalancedBody K) : -x∈axialBalancedBody K := by
  change (|x.1|,x.2)∈K at hx
  change (|-x.1|,-x.2)∈K
  rw [abs_neg]
  exact hflip _ _ hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem axialBalancedBody_mem_of_nonneg (K:Set (ℝ×E)) (p:ℝ×E) (hp:0≤p.1) :
    p∈axialBalancedBody K ↔ p∈K := by
  change (|p.1|,p.2)∈K↔p∈K
  rw [abs_of_nonneg hp]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem axialBalancedBody_ball_bounds (K:Set (ℝ×E)) {r R:ℝ}
    (hinner:ballSquared r⊆K) (houter:K⊆ballSquared R) :
    ballSquared r⊆axialBalancedBody K ∧ axialBalancedBody K⊆ballSquared R := by
  constructor
  · intro p hp
    apply hinner
    change |p.1|^2+‖p.2‖^2≤r^2
    rw [sq_abs]
    exact hp
  · intro p hp
    have H := houter hp
    change |p.1|^2+‖p.2‖^2≤R^2 at H
    rw [sq_abs] at H
    exact H

theorem compact_axialBalancedBody (K:Set (ℝ×E)) (hc:IsCompact K)
    {R:ℝ} (hR:0≤R) (houter:K⊆ballSquared R) : IsCompact (axialBalancedBody K) := by
  have hcont : Continuous (fun p:ℝ×E=>(|p.1|,p.2)) := (continuous_abs.comp continuous_fst).prodMk continuous_snd
  have hClosed : IsClosed (axialBalancedBody K) := hc.isClosed.preimage hcont
  apply (compact_ballSquared R hR).of_isClosed_subset hClosed
  intro p hp
  have H := houter hp
  change |p.1|^2+‖p.2‖^2≤R^2 at H
  rw [sq_abs] at H
  exact H

end OutwardTopGraph
#print axioms OutwardTopGraph.convex_vertical_segment_from_zero
#print axioms OutwardTopGraph.convex_axialBalancedBody
#print axioms OutwardTopGraph.axialBalancedBody_neg_mem
#print axioms OutwardTopGraph.axialBalancedBody_mem_of_nonneg
#print axioms OutwardTopGraph.axialBalancedBody_ball_bounds
#print axioms OutwardTopGraph.compact_axialBalancedBody
