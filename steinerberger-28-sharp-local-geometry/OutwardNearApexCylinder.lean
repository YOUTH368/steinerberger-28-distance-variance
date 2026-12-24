/- SPDX-License-Identifier: MIT -/
import OutwardAmbientLocalPatch
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed small product cylinder forced by a near-attaining apex at
axial height at least 1+h/2 and the actual inner ball. -/
def nearApexCylinder (E:Type*) [NormedAddCommGroup E] (h:ℝ) : Set (ℝ×E) :=
  Icc (1+h/16) (1+h/8) ×ˢ closedBall (0:E) (Real.sqrt h/8)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem near_apex_cylinder_subset_patch
    (K:Set (ℝ×E)) (hcv:Convex ℝ K)
    {h r:ℝ} (hh:0<h) (hsmall:h≤1/64)
    (hr:1+h/2≤r)
    (hinner:ballSquared (1-h)⊆K) (hapex:(r,(0:E))∈K) :
    nearApexCylinder E h⊆localProductPatch K h := by
  rintro ⟨z,y⟩ ⟨hz,hy⟩
  change 1+h/16≤z ∧ z≤1+h/8 at hz
  have hyN : ‖y‖≤Real.sqrt h/8 := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hy2 : ‖y‖^2≤h/64 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg y) hyN 2
    rw [div_pow,Real.sq_sqrt hh.le] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hy0 : (0,y)∈K := by
    apply hinner
    change (0:ℝ)^2+‖y‖^2≤(1-h)^2
    nlinarith [sq_nonneg h]
  have hy8 : (1-2*h,(8:ℝ)•y)∈K := by
    apply hinner
    change (1-2*h)^2+‖(8:ℝ)•y‖^2≤(1-h)^2
    rw [norm_smul,Real.norm_eq_abs,show |(8:ℝ)|=8 by norm_num,mul_pow]
    have hh2 := mul_le_mul_of_nonneg_left hsmall hh.le
    nlinarith
  let t := (7*r+(1-2*h))/8
  have ht : 1+h/8≤t := by unfold t; linarith
  have hty : (t,y)∈K := by
    have hp := hcv hapex hy8 (show (0:ℝ)≤7/8 by norm_num) (show (0:ℝ)≤1/8 by norm_num)
      (show (7:ℝ)/8+1/8=1 by norm_num)
    convert hp using 1
    · ext
      · change t=(7:ℝ)/8*r+1/8*(1-2*h)
        unfold t
        ring
      · change y=((7:ℝ)/8) • (0:E)+(1/8:ℝ)•((8:ℝ)•y)
        rw [smul_zero,zero_add,smul_smul]
        norm_num
  have ht0 : 0<t := by linarith
  have haz : 0≤z/t := div_nonneg (by linarith [hz.1]) ht0.le
  have hbz : 0≤1-z/t := by apply sub_nonneg.mpr; exact (div_le_one ht0).2 (hz.2.trans ht)
  have hzy : (z,y)∈K := by
    have hp := hcv hy0 hty hbz haz (show (1-z/t)+z/t=1 by ring)
    convert hp using 1
    · ext
      · change z=(1-z/t)*0+(z/t)*t
        field_simp; ring
      · change y=(1-z/t)•y+(z/t)•y
        rw [←add_smul,show (1-z/t)+z/t=1 by ring,one_smul]
  have hout : (z,y)∉ballSquared (E:=E) 1 := by
    intro hzB
    change z^2+‖y‖^2≤(1:ℝ)^2 at hzB
    nlinarith only [hz.1, hh, hzB,sq_nonneg ‖y‖,sq_nonneg (z-1)]
  refine ⟨Or.inl ⟨hzy,hout⟩,?_⟩
  change (z-1)^2+‖y‖^2≤16*h
  have hdz : |z-1|≤h/8 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdz 2
  rw [sq_abs,div_pow] at hsq
  have hh2 := mul_le_mul_of_nonneg_left hsmall hh.le
  nlinarith only [hsq,hy2,hh2,hh]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
omit [InnerProductSpace ℝ E] in
theorem near_apex_cylinder_radial_lower {h:ℝ} (x:ℝ×E)
    (hx:x∈nearApexCylinder E h) : h/8≤|x.1^2+‖x.2‖^2-1| := by
  have hz : 1+h/16≤x.1 := hx.1.1
  have hp : h/8≤x.1^2+‖x.2‖^2-1 := by nlinarith only [hz,sq_nonneg (x.1-1),sq_nonneg ‖x.2‖]
  exact hp.trans (le_abs_self _)

end OutwardTopGraph
#print axioms OutwardTopGraph.near_apex_cylinder_subset_patch
#print axioms OutwardTopGraph.near_apex_cylinder_radial_lower
