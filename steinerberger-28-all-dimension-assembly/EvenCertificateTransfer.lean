/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
set_option warningAsError true
noncomputable section
open Set
namespace EvenShellCertificate

/-- Exact one-cell certificate transfers from a polynomial approximation P
to the actual scalar G using absolute uniform errors. All margins are the
common rational bounds of the fourteen even-dimensional certificates. -/
theorem transfer_sign_and_derivative
    (G P : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hApprox : ∀ x ∈ Icc (0:ℝ) 1, |G x-P x|≤1/500)
    (hApprox' : ∀ x ∈ Ioo a b, |deriv G x-deriv P x|≤1/10)
    (hPleft : ∀ x ∈ Icc (0:ℝ) a, P x < -(1/3))
    (hPright : ∀ x ∈ Icc b (1:ℝ), (1/3)<P x)
    (hPinc : ∀ x ∈ Ioo a b, 4<deriv P x) :
    (∀ x ∈ Icc (0:ℝ) a, G x < -(1/3)+1/500) ∧
    (∀ x ∈ Icc b (1:ℝ), (1/3)-1/500<G x) ∧
    (∀ x ∈ Ioo a b, (39/10:ℝ)<deriv G x) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h := abs_le.mp (hApprox x ⟨hx.1,hx.2.trans (hab.le.trans hb)⟩)
    linarith [hPleft x hx]
  · intro x hx
    have h := abs_le.mp (hApprox x ⟨ha.trans (hab.le.trans hx.1),hx.2⟩)
    linarith [hPright x hx]
  · intro x hx
    have h := abs_le.mp (hApprox' x hx)
    linarith [hPinc x hx]

/-- Strict sign outside one increasing cell forces exactly one simple
upward crossing. No isolated-zero compactness or root finder is needed. -/
theorem unique_crossing
    (G : ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hG : ContinuousOn G (Icc (0:ℝ) 1))
    (hleft : ∀ x ∈ Icc (0:ℝ) a, G x<0)
    (hright : ∀ x ∈ Icc b (1:ℝ), 0<G x)
    (hinc : ∀ x ∈ Ioo a b, 0<deriv G x) :
    ∃ c ∈ Ioo a b,
      G c=0 ∧ 0<deriv G c ∧
      (∀ x ∈ Icc (0:ℝ) 1, G x=0 ↔ x=c) ∧
      (∀ x ∈ Ico (0:ℝ) c, G x<0) ∧
      (∀ x ∈ Ioc c (1:ℝ), 0<G x) := by
  have hGa : G a<0 := hleft a ⟨ha,le_rfl⟩
  have hGb : 0<G b := hright b ⟨le_rfl,hb⟩
  have hd : Icc a b ⊆ Icc (0:ℝ) 1 :=
    fun _ hx=>⟨ha.trans hx.1,hx.2.trans hb⟩
  have hcont := hG.mono hd
  have hMono : StrictMonoOn G (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro x hx
    exact hinc x (by simpa only [interior_Icc] using hx)
  obtain ⟨c,hc,hzero⟩ := intermediate_value_Icc hab.le hcont
    (show (0:ℝ) ∈ Icc (G a) (G b) from ⟨hGa.le,hGb.le⟩)
  have hca : a<c := by
    refine lt_of_le_of_ne hc.1 ?_
    intro h
    rw [←h] at hzero
    linarith
  have hcb : c<b := by
    refine lt_of_le_of_ne hc.2 ?_
    intro h
    rw [h] at hzero
    linarith
  have hl (x:ℝ) (hx:x∈Ico (0:ℝ) c) : G x<0 := by
    by_cases hxa:x≤a
    · exact hleft x ⟨hx.1,hxa⟩
    · have h := hMono ⟨le_of_not_ge hxa,hx.2.le.trans hc.2⟩ hc hx.2
      simpa only [hzero] using h
  have hr (x:ℝ) (hx:x∈Ioc c (1:ℝ)) : 0<G x := by
    by_cases hxb:b≤x
    · exact hright x ⟨hxb,hx.2⟩
    · have h := hMono hc ⟨hc.1.trans hx.1.le,le_of_not_ge hxb⟩ hx.1
      simpa only [hzero] using h
  refine ⟨c,⟨hca,hcb⟩,hzero,hinc c ⟨hca,hcb⟩,?_,hl,hr⟩
  intro x hx
  constructor
  · intro hz
    rcases lt_trichotomy x c with h|h|h
    · linarith [hl x ⟨hx.1,h⟩]
    · exact h
    · linarith [hr x ⟨h,hx.2⟩]
  · rintro rfl
    exact hzero

#print axioms transfer_sign_and_derivative
#print axioms unique_crossing
end EvenShellCertificate
