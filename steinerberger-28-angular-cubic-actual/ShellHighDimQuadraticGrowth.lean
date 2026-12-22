/- SPDX-License-Identifier: MIT -/
import ShellHighDimCoefficientContinuity
set_option warningAsError true
noncomputable section
open Set
namespace ShellHighDimScalar

def zcothDerivative (z : ℝ) : ℝ :=
  (Real.cosh z*Real.sinh z-z)/(Real.sinh z)^2

def weight (z : ℝ) : ℝ := z/(Real.sinh z)^2

theorem zcoth_hasDerivAt_explicit {z : ℝ} (hz : 0 < z) :
    HasDerivAt zcoth (zcothDerivative z) z := by
  have hp := Real.sinh_pos_iff.mpr hz
  have h := ((hasDerivAt_id' z).mul (Real.hasDerivAt_cosh z)).div (Real.hasDerivAt_sinh z) hp.ne'
  change HasDerivAt zcoth _ z at h
  convert h using 1
  unfold zcothDerivative
  have he := Real.cosh_sq_sub_sinh_sq z
  congr 1
  simp only [Pi.mul_apply,one_mul]
  nlinarith only [congrArg (fun a : ℝ => z*a) he]

theorem zcothDerivative_pos {z : ℝ} (hz : 0 < z) : 0 < zcothDerivative z := by
  unfold zcothDerivative
  apply div_pos _ (sq_pos_of_pos (Real.sinh_pos_iff.mpr hz))
  have h := Real.self_lt_sinh_iff.2 (show 0 < 2*z by positivity)
  rw [Real.sinh_two_mul] at h
  nlinarith

theorem weight_pos {z : ℝ} (hz : 0 < z) : 0 < weight z :=
  div_pos hz (sq_pos_of_pos (Real.sinh_pos_iff.mpr hz))

/-- Quadratic growth of the scalar objective on a concrete neighborhood of
its unique positive critical parameter. -/
theorem coefficient_local_quadratic_growth {r : ℝ} (hr : 0 < r)
    (hroot : zcoth r = 3/2) :
    ∃ k > 0, ∀ z ∈ Icc (r/2) (2*r),
      k*(z-r)^2 ≤ coefficient z-coefficient r := by
  let I := Icc (r/2) (2*r)
  have hI : IsCompact I := isCompact_Icc
  have hrI : r ∈ I := ⟨by linarith,by linarith⟩
  have hIpos (z : ℝ) (hz : z ∈ I) : 0 < z := by
    have h : r/2 ≤ z := hz.1
    linarith
  have hfCont : ContinuousOn zcothDerivative I := by
    intro z hz
    have hs := Real.sinh_pos_iff.mpr (hIpos z hz)
    exact (((Real.continuous_cosh.mul Real.continuous_sinh).sub continuous_id).continuousAt.div
      (Real.continuous_sinh.pow 2).continuousAt (pow_ne_zero _ hs.ne')).continuousWithinAt
  have hwCont : ContinuousOn weight I := by
    intro z hz
    have hs := Real.sinh_pos_iff.mpr (hIpos z hz)
    exact (continuous_id.continuousAt.div (Real.continuous_sinh.pow 2).continuousAt
      (pow_ne_zero _ hs.ne')).continuousWithinAt
  obtain ⟨p,hp,hMinP⟩ := hI.exists_isMinOn ⟨r,hrI⟩ hfCont
  obtain ⟨q,hq,hMinQ⟩ := hI.exists_isMinOn ⟨r,hrI⟩ hwCont
  let m := zcothDerivative p
  let b := weight q
  let k := b*m
  have hm : 0 < m := zcothDerivative_pos (hIpos p hp)
  have hb : 0 < b := weight_pos (hIpos q hq)
  have hk : 0 < k := mul_pos hb hm
  let F (z : ℝ) := zcoth z-m*z
  have hFDer (z : ℝ) (hz : 0 < z) : HasDerivAt F (zcothDerivative z-m) z := by
    have h := (zcoth_hasDerivAt_explicit hz).sub ((hasDerivAt_id' z).const_mul m)
    change HasDerivAt F _ z at h
    simpa only [mul_one] using h
  have hFmono : MonotoneOn F I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z hz => (hFDer z (hIpos z hz)).continuousAt.continuousWithinAt
    · intro z hz
      exact (hFDer z (hIpos z (interior_subset hz))).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [(hFDer z (hIpos z (interior_subset hz))).deriv]
      exact sub_nonneg.mpr (hMinP (interior_subset hz))
  let G (z : ℝ) := coefficient z-k*(z-r)^2
  have hGDer (z : ℝ) (hz : 0 < z) :
      HasDerivAt G (weight z*(2*zcoth z-3)-2*k*(z-r)) z := by
    have h := (coefficient_hasDerivAt hz).sub
      ((((hasDerivAt_id' z).sub_const r).pow 2).const_mul k)
    convert h using 1
    case e'_4 => rfl
    case e'_5 => rfl
    case e'_8 => rfl
    case e'_9 => norm_num [weight]; ring
  have hmono : MonotoneOn G (Icc r (2*r)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z hz
      exact (hGDer z (hr.trans_le hz.1)).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ Icc r (2*r) := interior_subset hz
      exact (hGDer z (hr.trans_le hz'.1)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Icc r (2*r) := interior_subset hz
      have hzI : z ∈ I := ⟨by linarith [hz'.1],hz'.2⟩
      have h := hFmono hrI hzI hz'.1
      change zcoth r-m*r ≤ zcoth z-m*z at h
      rw [hroot] at h
      have hd : m*(z-r) ≤ zcoth z-3/2 := by linarith
      have hd0 : 0 ≤ zcoth z-3/2 := (mul_nonneg hm.le (sub_nonneg.mpr hz'.1)).trans hd
      have hmul : k*(z-r) ≤ weight z*(zcoth z-3/2) := by
        calc
          _ = b*(m*(z-r)) := by dsimp [k]; ring
          _ ≤ b*(zcoth z-3/2) := mul_le_mul_of_nonneg_left hd hb.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (hMinQ hzI) hd0
      rw [(hGDer z (hr.trans_le hz'.1)).deriv]
      linarith only [hmul]
  have hanti : AntitoneOn G (Icc (r/2) r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz
      exact (hGDer z (by linarith [hz.1])).continuousAt.continuousWithinAt
    · intro z hz
      have hz' : z ∈ Icc (r/2) r := interior_subset hz
      exact (hGDer z (by linarith [hz'.1])).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Icc (r/2) r := interior_subset hz
      have hzI : z ∈ I := ⟨hz'.1,by linarith [hz'.2]⟩
      have h := hFmono hzI hrI hz'.2
      change zcoth z-m*z ≤ zcoth r-m*r at h
      rw [hroot] at h
      have hd : zcoth z-3/2 ≤ m*(z-r) := by linarith
      have hd0 : zcoth z-3/2 ≤ 0 := hd.trans (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hz'.2))
      have hmul : weight z*(zcoth z-3/2) ≤ k*(z-r) := by
        calc
          _ ≤ b*(zcoth z-3/2) := mul_le_mul_of_nonpos_right (hMinQ hzI) hd0
          _ ≤ b*(m*(z-r)) := mul_le_mul_of_nonneg_left hd hb.le
          _ = _ := by dsimp [k]; ring
      rw [(hGDer z (hIpos z hzI)).deriv]
      linarith only [hmul]
  refine ⟨k,hk,?_⟩
  intro z hz
  have hG : G r ≤ G z := by
    rcases le_total r z with h | h
    · exact hmono ⟨le_rfl,by linarith⟩ ⟨h,hz.2⟩ h
    · exact hanti ⟨hz.1,h⟩ ⟨by linarith,le_rfl⟩ h
  change coefficient r-k*(r-r)^2 ≤ coefficient z-k*(z-r)^2 at hG
  simp at hG
  linarith

#print axioms zcoth_hasDerivAt_explicit
#print axioms zcothDerivative_pos
#print axioms coefficient_local_quadratic_growth

end ShellHighDimScalar
