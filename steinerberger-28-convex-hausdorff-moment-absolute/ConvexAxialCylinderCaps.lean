/- SPDX-License-Identifier: MIT -/
import ConvexMissingInnerBall
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ConvexDistancePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The normalized supporting direction of a missing point. -/
theorem convex_missing_support_direction (K : Set E) (hK : IsClosed K)
    (hcv : Convex ℝ K) (hne : K.Nonempty) (h : ℝ)
    (y : E) (hy : ‖y‖ ≤ 1-h) (hyn : y ∉ K) :
    ∃ e : E, ‖e‖=1 ∧ ∀ z ∈ K, ⟪e,z⟫_ℝ < 1-h := by
  obtain ⟨f,u,hlt,huy⟩ := geometric_hahn_banach_closed_point hcv hK hyn
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hdual (z : E) : ⟪w,z⟫_ℝ = f z := InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro hw
    obtain ⟨z,hz⟩ := hne
    have h1 := hlt z hz
    rw [← hdual z,hw,inner_zero_left] at h1
    rw [← hdual y,hw,inner_zero_left] at huy
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let e := ‖w‖⁻¹ • w
  have heN : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hwpos.le),inv_mul_cancel₀ hwpos.ne']
  have heinner (z : E) : ⟪e,z⟫_ℝ = ‖w‖⁻¹*f z := by
    unfold e
    rw [real_inner_smul_left,hdual]
  have hsup (z : E) (hz : z ∈ K) : ⟪e,z⟫_ℝ < 1-h := by
    rw [heinner]
    have hzlt := (hlt z hz).trans huy
    calc
      _ < ‖w‖⁻¹*f y := mul_lt_mul_of_pos_left hzlt (inv_pos.mpr hwpos)
      _ = ⟪e,y⟫_ℝ := (heinner y).symm
      _ ≤ ‖e‖*‖y‖ := real_inner_le_norm _ _
      _ ≤ _ := by rw [heN,one_mul]; exact hy
  exact ⟨e,heN,hsup⟩

omit [FiniteDimensional ℝ E] in
/-- The inner cap contains a genuine axial cylinder: axial length h/2
and transverse squared radius h/2. This prepares the sharper cap-volume
exponent but does not yet compute its volume. -/
theorem convex_inner_axial_cylinder (K : Set E) (e : E) (he : ‖e‖=1)
    (h : ℝ) (hh : 0<h) (hh1 : h≤1/2)
    (hsup : ∀ z ∈ K, ⟪e,z⟫_ℝ < 1-h)
    (s : ℝ) (hs : s∈Icc (1-h) (1-h/2))
    (w : E) (hw : ⟪e,w⟫_ℝ=0) (hwN : ‖w‖^2≤h/2) :
    s • e+w ∈ closedBall (0:E) 1 \ K := by
  have hs0 : 0≤s := by linarith [hs.1]
  have hs1 : s≤1 := by linarith [hs.2]
  have horth : ⟪s • e,w⟫_ℝ=0 := by rw [real_inner_smul_left,hw,mul_zero]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0,he,mul_one] at hnorm
  have hs2 : s^2≤(1-h/2)^2 := (sq_le_sq₀ hs0 (by linarith : 0≤1-h/2)).mpr hs.2
  have hnorm2 : ‖s • e+w‖^2≤1 := by
    have hpoly := mul_nonneg hh.le (show 0≤2-h by linarith)
    nlinarith only [hnorm,hs2,hwN,hpoly]
  have hnorm1 : ‖s • e+w‖≤1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm2)
  have hinner : ⟪e,s • e+w⟫_ℝ=s := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hw]
    ring
  exact ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hnorm1,
    fun hz => by
      have hh := hsup _ hz
      rw [hinner] at hh
      exact (not_lt_of_ge hs.1) hh⟩

omit [FiniteDimensional ℝ E] in
/-- An outer protrusion creates a genuine axial cylinder outside the
unit ball. The transverse squared radius is h/32 and axial length h/4.
The in-ball radius is 1-eps, with eps≤h/2. -/
theorem convex_outer_axial_cylinder (K : Set E) (hcv : Convex ℝ K)
    (e : E) (he : ‖e‖=1) (h eps R : ℝ)
    (hh : 0<h) (hh1 : h≤1/2) (_heps : 0≤eps) (hepsh : eps≤h/2)
    (hInner : closedBall (0:E) (1-eps) ⊆ K)
    (hR : 1+h≤R) (hx : R • e ∈ K)
    (s : ℝ) (hs : s∈Icc (1+h/4) (1+h/2))
    (w : E) (hw : ⟪e,w⟫_ℝ=0) (hwN : ‖w‖^2≤h/32) :
    s • e+w ∈ K \ closedBall (0:E) 1 := by
  let t := (R-s)/(R-(1-h))
  have hden : 0<R-(1-h) := by linarith
  have ht1 : t≤1 := (div_le_one hden).mpr (by linarith [hs.1])
  have ht4 : (1/4:ℝ)≤t := by
    apply (le_div_iff₀ hden).mpr
    linarith [hs.2,hR]
  have ht0 : 0<t := by linarith
  let v := t⁻¹ • w
  have hvOrth : ⟪e,v⟫_ℝ=0 := by unfold v; rw [real_inner_smul_right,hw,mul_zero]
  have htInv : t⁻¹≤4 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ ht0).mpr
    linarith
  have hvN : ‖v‖^2 ≤ h/2 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht0.le),mul_pow]
    have hsq : (t⁻¹)^2≤(4:ℝ)^2 := (sq_le_sq₀ (inv_nonneg.mpr ht0.le) (by norm_num)).mpr htInv
    calc
      _ ≤ (4:ℝ)^2*‖w‖^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ ≤ (4:ℝ)^2*(h/32) := mul_le_mul_of_nonneg_left hwN (sq_nonneg _)
      _ = _ := by ring
  let p := (1-h) • e+v
  have hpOrth : ⟪(1-h) • e,v⟫_ℝ=0 := by rw [real_inner_smul_left,hvOrth,mul_zero]
  have hp2 := norm_add_sq_eq_norm_sq_add_norm_sq_real hpOrth
  change ‖p‖*‖p‖=‖(1-h) • e‖*‖(1-h) • e‖+‖v‖*‖v‖ at hp2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-h),he,mul_one] at hp2
  have hInR : 0≤1-eps := by linarith
  have hpN : ‖p‖≤1-eps := by
    apply (sq_le_sq₀ (norm_nonneg _) hInR).mp
    have hprod2 : h/2≤(h-eps)*(2-h-eps) := by
      calc
        _≤ (h-eps)*1 := by linarith
        _≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith only [hp2,hvN,hprod2]
  have hpK : p∈K := hInner (by simpa only [Metric.mem_closedBall,dist_zero_right] using hpN)
  have hcoef : (1-t)*R+t*(1-h)=s := by
    have htEq : t*(R-(1-h))=R-s := by
      unfold t
      exact div_mul_cancel₀ _ hden.ne'
    nlinarith only [htEq]
  have hcomb : (1-t) • (R • e)+t • p=s • e+w := by
    unfold p v
    rw [smul_add,smul_smul,smul_smul,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul,
      ← add_assoc,← add_smul,hcoef]
  have hzK : s • e+w∈K := by
    rw [← hcomb]
    exact hcv hx hpK (sub_nonneg.mpr ht1) ht0.le (by ring)
  have hinner : ⟪e,s • e+w⟫_ℝ=s := by
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,hw]
    ring
  have hnorm : 1<‖s • e+w‖ := by
    have hcs := real_inner_le_norm e (s • e+w)
    rw [hinner,he,one_mul] at hcs
    linarith [hs.1]
  exact ⟨hzK,by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hnorm⟩

#print axioms convex_missing_support_direction
#print axioms convex_inner_axial_cylinder
#print axioms convex_outer_axial_cylinder
end ConvexDistancePolar
