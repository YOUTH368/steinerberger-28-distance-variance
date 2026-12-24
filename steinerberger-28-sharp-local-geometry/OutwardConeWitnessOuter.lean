/- SPDX-License-Identifier: MIT -/
import OutwardConeWitnessBody
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual outer profile of the compact convex witness agrees exactly
with the original sphere. -/
theorem coneWitness_top_outer {a q R S:ℝ}
    (hq:0≤q) (hR:0<R) (hS:0<S) (hunit:S^2+R^2=1)
    (hjoin:a-q*R=S) (hslope:q≤R/S)
    (y:E) (hy:R≤‖y‖) (hy1:‖y‖<1) :
    top (coneWitnessBody (E:=E) a q S⁻¹) y = Real.sqrt (1-‖y‖^2) := by
  let s := Real.sqrt (1-‖y‖^2)
  let K := coneWitnessBody (E:=E) a q S⁻¹
  have hss : s^2+‖y‖^2=1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith only [sq_nonneg (‖y‖-1),norm_nonneg y,hy1])]
    ring
  have hs : 0<s := by
    unfold s
    apply Real.sqrt_pos.2
    nlinarith [norm_nonneg y]
  have hSle : s≤S := by
    by_contra! hn
    nlinarith only [hss,hunit,hs,hS,hn,hy,hR]
  have htan : S*s+R*‖y‖≤1 := by
    nlinarith only [hss,hunit,sq_nonneg (S-s),sq_nonneg (R-‖y‖)]
  have hline : s≤a-q*‖y‖ := by
    have hslope := (le_div_iff₀ hS).mp hslope
    have hm := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hy)
    have hj := congrArg (fun x:ℝ=>S*x) hjoin
    apply le_of_mul_le_mul_left _ hS
    nlinarith only [htan,hm,hj,hunit]
  have hpoint : (s,y)∈K := by
    refine ⟨ball_subset_rounded _ ?_,?_⟩
    · change s^2+‖y‖^2≤(1:ℝ)^2
      linarith
    · change s+q*‖y‖≤a
      linarith
  obtain ⟨hcK,_⟩ := compact_convex_coneWitnessBody (E:=E) a q S⁻¹ hq
  have hA : s*S⁻¹≤1 := by
    rw [←div_eq_mul_inv,div_le_one hS]
    exact hSle
  have htop := top_mem K hcK y ⟨_,hpoint⟩
  have hup := rounded_support S⁻¹ s y hss.le hA htop.1
  change s*top K y+⟪y,y⟫_ℝ≤1 at hup
  rw [real_inner_self_eq_norm_sq] at hup
  have hmul : s*top K y≤s*s := by nlinarith only [hup,hss]
  exact le_antisymm (le_of_mul_le_mul_left hmul hs) (le_top_of_mem K hcK hpoint)

omit [FiniteDimensional ℝ E] in
/-- The bottom sphere point is in the witness, and all witness
vertical coordinates lie above it. -/
theorem coneWitness_bottom {a q A:ℝ} (hq:0≤q) (hqa:q≤a) (hA:0≤A)
    (y:E) (hy:‖y‖<1) :
    let s := Real.sqrt (1-‖y‖^2)
    (-s,y)∈coneWitnessBody (E:=E) a q A ∧
      ∀ z : ℝ, (z,y)∈coneWitnessBody (E:=E) a q A → -s≤z := by
  dsimp only
  let s := Real.sqrt (1-‖y‖^2)
  have hs : 0<s := by
    unfold s
    apply Real.sqrt_pos.2
    nlinarith [norm_nonneg y]
  have hss : s^2+‖y‖^2=1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith [norm_nonneg y])]
    ring
  constructor
  · refine ⟨ball_subset_rounded _ ?_,?_⟩
    · change (-s)^2+‖y‖^2≤(1:ℝ)^2
      linarith only [hss]
    · change -s+q*‖y‖≤a
      have hh := mul_le_mul_of_nonneg_left hy.le hq
      linarith
  · intro z hz
    have hh := rounded_support A (-s) y (by nlinarith only [hss])
      (by linarith only [mul_nonneg hs.le hA]) hz.1
    change (-s)*z+⟪y,y⟫_ℝ≤1 at hh
    rw [real_inner_self_eq_norm_sq] at hh
    apply le_of_mul_le_mul_left _ hs
    nlinarith only [hh,hss]

end OutwardTopGraph
#print axioms OutwardTopGraph.coneWitness_top_outer
#print axioms OutwardTopGraph.coneWitness_bottom
