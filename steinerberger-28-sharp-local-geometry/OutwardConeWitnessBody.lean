/- SPDX-License-Identifier: MIT -/
import OutwardTopSliceGeometry
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option warningAsError true
noncomputable section
open Set Metric
open scoped InnerProductSpace

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Rounded body consisting of the convex hull of the unit ball and a
tangent extrapolation apex on the vertical axis. -/
def roundedBody (A:ℝ) : Set (ℝ×E) := convexHull ℝ (insert (A,0) (ballSquared 1))

/-- Cut the rounded body by the lower-slope cone. This construction is
globally convex without needing an unproved piecewise gluing criterion. -/
def coneWitnessBody (a q A:ℝ) : Set (ℝ×E) :=
  roundedBody A ∩ {x | x.1+q*‖x.2‖≤a}

omit [FiniteDimensional ℝ E] in
theorem ballSquared_preimage (r:ℝ) (hr:0≤r) :
    ballSquared (E:=E) r =
      (WithLp.linearEquiv 2 ℝ (ℝ×E)).symm ⁻¹' closedBall (0:WithLp 2 (ℝ×E)) r := by
  ext x
  rw [mem_preimage,mem_closedBall,dist_zero_right]
  change x.1^2+‖x.2‖^2≤r^2 ↔ ‖(WithLp.linearEquiv 2 ℝ (ℝ×E)).symm x‖≤r
  rw [←sq_le_sq₀ (norm_nonneg _) hr,WithLp.prod_norm_sq_eq_of_L2]
  change _ ↔ ‖x.1‖^2+‖x.2‖^2≤r^2
  rw [Real.norm_eq_abs,sq_abs]

omit [FiniteDimensional ℝ E] in
theorem convex_ballSquared (r:ℝ) (hr:0≤r) : Convex ℝ (ballSquared (E:=E) r) := by
  rw [ballSquared_preimage r hr]
  exact (convex_closedBall _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (ℝ×E)).symm.toLinearMap

theorem compact_ballSquared (r:ℝ) (hr:0≤r) : IsCompact (ballSquared (E:=E) r) := by
  rw [ballSquared_preimage r hr,←LinearEquiv.image_eq_preimage_symm]
  exact (isCompact_closedBall (0:WithLp 2 (ℝ×E)) r).image
    (WithLp.linearEquiv 2 ℝ (ℝ×E)).toLinearMap.continuous_of_finiteDimensional

theorem roundedBody_compact (A:ℝ) : IsCompact (roundedBody (E:=E) A) := by
  have hB := compact_ballSquared (E:=E) 1 zero_le_one
  have hcv := convex_ballSquared (E:=E) 1 zero_le_one
  have h0 : ((0:ℝ),(0:E))∈ballSquared 1 := by unfold ballSquared; simp
  rw [roundedBody,convexHull_insert ⟨_,h0⟩,hcv.convexHull_eq]
  let f : ℝ×(ℝ×E) → ℝ×E := fun p => (1-p.1)•(A,(0:E))+p.1•p.2
  have hf : Continuous f := by unfold f; fun_prop
  have hEq : convexJoin ℝ ({(A,(0:E))}:Set (ℝ×E)) (ballSquared 1) =
      f '' (Icc (0:ℝ) 1 ×ˢ ballSquared 1) := by
    ext x
    rw [mem_convexJoin]
    constructor
    · rintro ⟨p,hp,z,hz,hx⟩
      have hp' : p=(A,0) := hp
      subst p
      rw [segment_eq_image] at hx
      obtain ⟨t,ht,hxt⟩ := hx
      exact ⟨(t,z),⟨ht,hz⟩,hxt⟩
    · rintro ⟨⟨t,z⟩,ht,hxt⟩
      refine ⟨(A,0),rfl,z,ht.2,?_⟩
      rw [segment_eq_image]
      exact ⟨t,ht.1,hxt⟩
  rw [hEq]
  exact (isCompact_Icc.prod hB).image hf

omit [FiniteDimensional ℝ E] in
theorem convex_coneCut (a q:ℝ) (hq:0≤q) :
    Convex ℝ {p:ℝ×E | p.1+q*‖p.2‖≤a} := by
  intro x hx y hy u v hu hv huv
  change (u*x.1+v*y.1)+q*‖u•x.2+v•y.2‖≤a
  have ht := norm_add_le (u•x.2) (v•y.2)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at ht
  have hq' := mul_le_mul_of_nonneg_left ht hq
  change x.1+q*‖x.2‖≤a at hx
  change y.1+q*‖y.2‖≤a at hy
  have h₁ := mul_le_mul_of_nonneg_left hx hu
  have h₂ := mul_le_mul_of_nonneg_left hy hv
  nlinarith only [hq',h₁,h₂,congrArg (fun x=>x*a) huv]

theorem compact_convex_coneWitnessBody (a q A:ℝ) (hq:0≤q) :
    IsCompact (coneWitnessBody (E:=E) a q A) ∧ Convex ℝ (coneWitnessBody (E:=E) a q A) :=
  ⟨(roundedBody_compact A).inter_right (isClosed_le (by fun_prop) continuous_const),
    (convex_convexHull ℝ _).inter (convex_coneCut a q hq)⟩

omit [FiniteDimensional ℝ E] in
theorem ball_subset_rounded (A:ℝ) : ballSquared (E:=E) 1 ⊆ roundedBody A :=
  fun _ hx => subset_convexHull ℝ _ (mem_insert_of_mem _ hx)

omit [FiniteDimensional ℝ E] in
theorem apex_mem_rounded (A:ℝ) : (A,(0:E))∈roundedBody A := subset_convexHull ℝ _ (mem_insert _ _)

omit [FiniteDimensional ℝ E] in
/-- Supporting halfspace of the rounded body: every unit-ball support
normal that does not cut the added apex also bounds their convex hull. -/
theorem rounded_support (A s:ℝ) (y:E)
    (hn : s^2+‖y‖^2≤1) (hA : s*A≤1)
    {x:ℝ×E} (hx : x∈roundedBody A) : s*x.1+⟪y,x.2⟫_ℝ≤1 := by
  let H : Set (ℝ×E) := {x | s*x.1+⟪y,x.2⟫_ℝ≤1}
  have hcv : Convex ℝ H := by
    intro x hx y' hy u v hu hv huv
    change s*(u*x.1+v*y'.1)+⟪y,u•x.2+v•y'.2⟫_ℝ≤1
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change s*x.1+⟪y,x.2⟫_ℝ≤1 at hx
    change s*y'.1+⟪y,y'.2⟫_ℝ≤1 at hy
    have h₁ := mul_le_mul_of_nonneg_left hx hu
    have h₂ := mul_le_mul_of_nonneg_left hy hv
    nlinarith only [h₁,h₂,huv]
  have hsub : insert (A,(0:E)) (ballSquared 1) ⊆ H := by
    rintro z (rfl|hz)
    · change s*A+⟪y,(0:E)⟫_ℝ≤1
      rwa [inner_zero_right,add_zero]
    · change z.1^2+‖z.2‖^2≤(1:ℝ)^2 at hz
      change s*z.1+⟪y,z.2⟫_ℝ≤1
      nlinarith only [hn,hz,real_inner_le_norm y z.2,sq_nonneg (s-z.1),sq_nonneg (‖y‖-‖z.2‖)]
  exact convexHull_min hsub hcv hx

/-- Actual top profile inside the matching radius. The tangent extrapolation
body has upper height at least the desired lower-slope cone, so cutting it
produces exactly that cone on the entire inner disk. -/
theorem coneWitness_top_inner {a q R S:ℝ}
    (hq:0≤q) (hR:0<R) (hR1:R≤1) (hS:0<S) (hunit:S^2+R^2=1)
    (hjoin:a-q*R=S) (hslope:q≤R/S)
    (y:E) (hy:‖y‖≤R) :
    top (coneWitnessBody (E:=E) a q S⁻¹) y = a-q*‖y‖ := by
  let A := S⁻¹
  let H := roundedBody (E:=E) A
  let K := coneWitnessBody (E:=E) a q A
  have hcH : IsCompact H := roundedBody_compact A
  have hcvH : Convex ℝ H := convex_convexHull ℝ _
  obtain ⟨hcK,_⟩ := compact_convex_coneWitnessBody (E:=E) a q A hq
  have hy1 : ‖y‖≤1 := hy.trans hR1
  have h0 : ((0:ℝ),y)∈H := by
    apply ball_subset_rounded A
    change (0:ℝ)^2+‖y‖^2≤(1:ℝ)^2
    simpa using pow_le_pow_left₀ (norm_nonneg _) hy1 2
  have hAeq : A=S+(R/S)*R := by
    unfold A
    field_simp
    linarith
  have hLine : a-q*‖y‖≤A-(R/S)*‖y‖ := by
    rw [hAeq]
    have hh := mul_nonneg (sub_nonneg.mpr hslope) (sub_nonneg.mpr hy)
    nlinarith only [hjoin,hh]
  have hapos : 0≤a-q*‖y‖ := by
    have hh := mul_le_mul_of_nonneg_left hy hq
    linarith
  have htangent : (A-(R/S)*‖y‖,y)∈H := by
    by_cases hy0 : y=0
    · simpa [hy0] using apex_mem_rounded (E:=E) A
    let w := (R/‖y‖) • y
    have hyN : 0<‖y‖ := norm_pos_iff.mpr hy0
    have hw : ‖w‖=R := by
      unfold w
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hR.le hyN.le),div_mul_cancel₀ _ hyN.ne']
    have htan : (S,w)∈H := by
      apply ball_subset_rounded A
      change S^2+‖w‖^2≤(1:ℝ)^2
      rw [hw]
      norm_num
      exact hunit.le
    let t := ‖y‖/R
    have ht : 0≤t := div_nonneg (norm_nonneg _) hR.le
    have ht1 : t≤1 := (div_le_one hR).2 hy
    have hm := hcvH (apex_mem_rounded (E:=E) A) htan (sub_nonneg.mpr ht1) ht
      (show 1-t+t=1 by ring)
    have heq : (1-t)•(A,(0:E))+t•(S,w)=(A-(R/S)*‖y‖,y) := by
      change ((1-t)*A+t*S,(1-t)•(0:E)+t•w)=_
      congr 1
      · rw [hAeq]; unfold t; field_simp; ring
      · rw [smul_zero,zero_add]
        unfold t w
        rw [smul_smul]
        have hcoe : ‖y‖ / R * (R / ‖y‖)=1 := by field_simp
        rw [hcoe,one_smul]
    rwa [heq] at hm
  have hpoint : (a-q*‖y‖,y)∈K := by
    refine ⟨vertical_between_zero_top_mem H hcH hcvH h0 hapos
      (hLine.trans (le_top_of_mem H hcH htangent)),?_⟩
    change a-q*‖y‖+q*‖y‖≤a
    linarith
  have hlo := le_top_of_mem K hcK hpoint
  have hhi := (top_mem K hcK y ⟨_,hpoint⟩).2
  change top K y+q*‖y‖≤a at hhi
  exact le_antisymm (by linarith) hlo

end OutwardTopGraph
#print axioms OutwardTopGraph.compact_convex_coneWitnessBody
#print axioms OutwardTopGraph.rounded_support
#print axioms OutwardTopGraph.coneWitness_top_inner
