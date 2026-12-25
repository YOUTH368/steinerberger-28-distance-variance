/- SPDX-License-Identifier: MIT -/
import CalibratedRadialLevel
set_option warningAsError true
noncomputable section
namespace OutwardTopGraph

/-- Depth of the negative minimum of the interior calibrated parabola. -/
def calibratedNegativeDepth (T : ℝ) : ℝ := ((1+T^2/2)/T)^2/2-1

/-- Inner and outer radii of a strictly negative signed-excess sublevel. -/
def calibratedNegativeInnerRadius (T τ : ℝ) : ℝ :=
  let c := (1+T^2/2)/T
  c-Real.sqrt (c^2-2*(1+τ))

def calibratedNegativeOuterRadius (T τ : ℝ) : ℝ :=
  let c := (1+T^2/2)/T
  c+Real.sqrt (c^2-2*(1+τ))

/-- The vertex of the calibrated parabola is strictly between zero and T
when the matching radius squared exceeds two. The exact minimum over
nonnegative radii is minus the calibrated negative depth. -/
theorem calibrated_negative_depth_spec {T : ℝ} (hT : 0<T) (hT2 : 2<T^2) :
    0<calibratedNegativeDepth T ∧
    calibratedRadialValue T ((1+T^2/2)/T) = -calibratedNegativeDepth T ∧
    ∀ u : ℝ, 0≤u → -calibratedNegativeDepth T ≤ calibratedRadialValue T u := by
  let c := (1+T^2/2)/T
  have hc : 0<c := by unfold c; positivity
  have hcT : c*T=1+T^2/2 := by unfold c; field_simp
  have hc_LT : c<T := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hT.le
    nlinarith only [hm,hcT,hT2]
  have hdpos : 0<calibratedNegativeDepth T := by
    change 0<c^2/2-1
    have hp : 0<(T-c)^2 := sq_pos_of_pos (sub_pos.mpr hc_LT)
    nlinarith only [hcT,hp]
  refine ⟨hdpos,?_,?_⟩
  · change calibratedRadialValue T c = -(c^2/2-1)
    unfold calibratedRadialValue
    rw [if_pos hc_LT.le]
    change 1-c*c+c^2/2= -(c^2/2-1)
    ring
  · intro u _
    unfold calibratedRadialValue
    by_cases hu:u≤T
    · rw [if_pos hu]
      change -(c^2/2-1) ≤ 1-c*u+u^2/2
      nlinarith only [sq_nonneg (u-c)]
    · rw [if_neg hu]
      linarith only [hdpos]

/-- Exact negative sublevel set of the signed calibrated radial profile:
for any level strictly above the negative minimum and below zero, the
sublevel is precisely a closed annulus, wholly inside the cone disk. -/
theorem calibrated_negative_radial_level_radius_spec {T τ : ℝ}
    (hT : 0<T) (hT2 : 2<T^2) (hτ : 0<τ)
    (hτdepth : τ<calibratedNegativeDepth T) :
    0<calibratedNegativeInnerRadius T τ ∧
    calibratedNegativeInnerRadius T τ<calibratedNegativeOuterRadius T τ ∧
    calibratedNegativeOuterRadius T τ<T ∧
    calibratedRadialValue T (calibratedNegativeInnerRadius T τ) = -τ ∧
    calibratedRadialValue T (calibratedNegativeOuterRadius T τ) = -τ ∧
    ∀ u:ℝ, 0≤u → (calibratedRadialValue T u≤-τ ↔
      calibratedNegativeInnerRadius T τ≤u ∧ u≤calibratedNegativeOuterRadius T τ) := by
  let c := (1+T^2/2)/T
  let q := c^2-2*(1+τ)
  let s := Real.sqrt q
  let a := c-s
  let b := c+s
  have hc : 0<c := by unfold c; positivity
  have hcT : c*T=1+T^2/2 := by unfold c; field_simp
  have hc_LT : c<T := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hT.le
    nlinarith only [hm,hcT,hT2]
  have hq : 0<q := by
    change τ<c^2/2-1 at hτdepth
    unfold q
    linarith only [hτdepth]
  have hs : 0<s := Real.sqrt_pos.2 hq
  have hs2 : s^2=q := Real.sq_sqrt hq.le
  have hsc : s<c := by
    apply (sq_lt_sq₀ hs.le hc.le).1
    rw [hs2]
    unfold q
    linarith only [hτ]
  have ha : 0<a := by unfold a; linarith only [hsc]
  have hab : a<b := by unfold a b; linarith only [hs]
  have hsT : s<T-c := by
    apply (sq_lt_sq₀ hs.le (sub_nonneg.mpr hc_LT.le)).1
    rw [hs2]
    unfold q
    nlinarith only [hcT,hτ]
  have hbT : b<T := by unfold b; linarith only [hsT]
  have haT : a<T := hab.trans hbT
  have hfactor (u:ℝ) : 1-c*u+u^2/2+τ=(u-a)*(u-b)/2 := by
    unfold a b
    unfold q at hs2
    nlinarith only [hs2]
  change 0<a ∧ a<b ∧ b<T ∧ calibratedRadialValue T a = -τ ∧
    calibratedRadialValue T b = -τ ∧
    ∀ u:ℝ, 0≤u → (calibratedRadialValue T u≤-τ ↔ a≤u ∧ u≤b)
  refine ⟨ha,hab,hbT,?_,?_,?_⟩
  · unfold calibratedRadialValue
    rw [if_pos haT.le]
    change 1-c*a+a^2/2= -τ
    have H := hfactor a
    rw [sub_self,zero_mul,zero_div] at H
    linarith only [H]
  · unfold calibratedRadialValue
    rw [if_pos hbT.le]
    change 1-c*b+b^2/2= -τ
    have H := hfactor b
    rw [sub_self,mul_zero,zero_div] at H
    linarith only [H]
  · intro u _
    unfold calibratedRadialValue
    by_cases hu:u≤T
    · rw [if_pos hu]
      change (1-c*u+u^2/2≤-τ ↔ a≤u ∧ u≤b)
      have H := hfactor u
      constructor
      · intro hg
        constructor
        · by_contra! h
          have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h)
            (sub_neg.mpr (h.trans hab))
          linarith only [hg,H,hp]
        · by_contra! h
          have hp := mul_pos (sub_pos.mpr (hab.trans h)) (sub_pos.mpr h)
          linarith only [hg,H,hp]
      · rintro ⟨hla,hlb⟩
        have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hla) (sub_nonpos.mpr hlb)
        linarith only [H,hp]
    · rw [if_neg hu]
      constructor
      · intro hn; linarith only [hn,hτ]
      · rintro ⟨_,hub⟩; exact False.elim (hu (hub.trans hbT.le))

end OutwardTopGraph
#print axioms OutwardTopGraph.calibrated_negative_depth_spec
#print axioms OutwardTopGraph.calibrated_negative_radial_level_radius_spec
