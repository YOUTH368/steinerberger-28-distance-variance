/- SPDX-License-Identifier: MIT -/
import OutwardNearApexCylinder
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A small cylinder forced by a genuine point with radial height at least
any fixed positive proportion τ of the maximal height. -/
def positiveRadialLevelCylinder (E:Type*) [NormedAddCommGroup E] (τ h:ℝ) : Set (ℝ×E) :=
  Icc (1+τ*h/4) (1+τ*h/2) ×ˢ closedBall (0:E) ((τ/8)*Real.sqrt h)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem positive_radial_level_cylinder_subset_patch
    (K:Set (ℝ×E)) (hcv:Convex ℝ K)
    {h r τ:ℝ} (hh:0<h) (hsmall:h≤1/64) (hτ:0<τ) (hτ1:τ≤1)
    (hr:1+τ*h≤r)
    (hinner:ballSquared (1-h)⊆K) (hapex:(r,(0:E))∈K) :
    positiveRadialLevelCylinder E τ h⊆localProductPatch K h := by
  let t := τ/8
  have ht : 0<t := by unfold t; positivity
  have ht8 : t≤1/8 := by unfold t; linarith
  rintro ⟨z,y⟩ ⟨hz,hy⟩
  change 1+τ*h/4≤z ∧ z≤1+τ*h/2 at hz
  have hyN : ‖y‖≤t*Real.sqrt h := by simpa only [positiveRadialLevelCylinder,mem_closedBall,dist_zero_right] using hy
  have hyN' : ‖y‖≤Real.sqrt h/8 := by
    have hp := mul_le_mul_of_nonneg_right ht8 (Real.sqrt_nonneg h)
    linarith
  have hy2 : ‖y‖^2≤h/64 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg y) hyN' 2
    rw [div_pow,Real.sq_sqrt hh.le] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hy0 : (0,y)∈K := by
    apply hinner
    change (0:ℝ)^2+‖y‖^2≤(1-h)^2
    nlinarith [sq_nonneg h]
  have hyScaled : (1-2*h,t⁻¹•y)∈K := by
    apply hinner
    change (1-2*h)^2+‖t⁻¹•y‖^2≤(1-h)^2
    have hyS : ‖t⁻¹•y‖≤Real.sqrt h := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
      have hu := mul_le_mul_of_nonneg_left hyN (inv_nonneg.mpr ht.le)
      rw [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] at hu
      exact hu
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hyS 2
    rw [Real.sq_sqrt hh.le] at hsq
    have hh2 := mul_le_mul_of_nonneg_left hsmall hh.le
    nlinarith
  let q := (1-t)*r+t*(1-2*h)
  have hq : 1+τ*h/2≤q := by
    have hmul := mul_le_mul_of_nonneg_left hr (by linarith : 0≤1-t)
    have hτt : τ*t≤t := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ1 ht.le
    have hτth := mul_le_mul_of_nonneg_right hτt hh.le
    have hth : t*h=τ*h/8 := by unfold t; ring
    unfold q
    nlinarith only [hmul,hτth,hth,hh,hτ,mul_nonneg hτ.le hh.le]
  have hqy : (q,y)∈K := by
    have hp := hcv hapex hyScaled (show 0≤1-t by linarith) ht.le (show (1-t)+t=1 by ring)
    convert hp using 1
    · ext
      · change q=(1-t)*r+t*(1-2*h); rfl
      · change y=(1-t)•(0:E)+t•(t⁻¹•y)
        rw [smul_zero,zero_add,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have hτh : 0<τ*h := mul_pos hτ hh
  have hq0 : 0<q := by linarith
  have haz : 0≤z/q := div_nonneg (by linarith [hz.1]) hq0.le
  have hbz : 0≤1-z/q := by apply sub_nonneg.mpr; exact (div_le_one hq0).2 (hz.2.trans hq)
  have hzy : (z,y)∈K := by
    have hp := hcv hy0 hqy hbz haz (show (1-z/q)+z/q=1 by ring)
    convert hp using 1
    · ext
      · change z=(1-z/q)*0+(z/q)*q
        field_simp; ring
      · change y=(1-z/q)•y+(z/q)•y
        rw [←add_smul,show (1-z/q)+z/q=1 by ring,one_smul]
  have hout : (z,y)∉ballSquared (E:=E) 1 := by
    intro hzB
    change z^2+‖y‖^2≤(1:ℝ)^2 at hzB
    nlinarith only [hz.1, hτh, hzB,sq_nonneg ‖y‖,sq_nonneg (z-1)]
  refine ⟨Or.inl ⟨hzy,hout⟩,?_⟩
  change (z-1)^2+‖y‖^2≤16*h
  have hτhh := mul_le_mul_of_nonneg_right hτ1 hh.le
  have hdz : |z-1|≤h/2 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdz 2
  rw [sq_abs,div_pow] at hsq
  have hh2 := mul_le_mul_of_nonneg_left hsmall hh.le
  nlinarith only [hsq,hy2,hh2,hh]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem positive_radial_level_cylinder_radial_lower {h τ:ℝ} (x:ℝ×E)
    (hx:x∈positiveRadialLevelCylinder E τ h) : τ*h/2≤|x.1^2+‖x.2‖^2-1| := by
  have hz : 1+τ*h/4≤x.1 := hx.1.1
  have hp : τ*h/2≤x.1^2+‖x.2‖^2-1 := by nlinarith only [hz,sq_nonneg (x.1-1),sq_nonneg ‖x.2‖]
  exact hp.trans (le_abs_self _)

end OutwardTopGraph
#print axioms OutwardTopGraph.positive_radial_level_cylinder_subset_patch
#print axioms OutwardTopGraph.positive_radial_level_cylinder_radial_lower
