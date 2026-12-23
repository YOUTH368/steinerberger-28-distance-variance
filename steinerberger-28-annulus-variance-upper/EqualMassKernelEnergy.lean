/- SPDX-License-Identifier: MIT -/
import EqualMassIntegralExchange
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ConvexDistancePolarSharp
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bilinear energy comparison with a first-order potential term and a
quadratic mass-exchange term. The cross-integral identity is explicit, so the
lemma may be used for any symmetric kernel once its Fubini hypotheses hold. -/
theorem uniformRestriction_kernelEnergy_exchange_abs_le
    (μ : Measure Ω) (K B : Set Ω) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hV : μ K=μ B) (hpos : μ B≠0) (hfin : μ B≠∞) (F : Ω → Ω → ℝ)
    (hFK : ∀ x∈(K\B)∪(B\K), IntegrableOn (F x) K μ)
    (hFB : ∀ x∈(K\B)∪(B\K), IntegrableOn (F x) B μ)
    (M : ℝ) (hM : 0≤M)
    (hbound : ∀ x∈(K\B)∪(B\K),∀ y∈(K\B)∪(B\K), |F x y|≤M)
    (c C : ℝ) (hC : 0≤C)
    (hpotK : IntegrableOn (fun x => ∫ y,F x y ∂uniformRestriction μ K) K μ)
    (hpotB : IntegrableOn (fun x => ∫ y,F x y ∂uniformRestriction μ K) B μ)
    (hbaseK : IntegrableOn (fun x => ∫ y,F x y ∂uniformRestriction μ B) K μ)
    (hbaseB : IntegrableOn (fun x => ∫ y,F x y ∂uniformRestriction μ B) B μ)
    (hcross : (∫ x, (∫ y,F x y ∂uniformRestriction μ K) ∂uniformRestriction μ B)=
      (∫ x, (∫ y,F x y ∂uniformRestriction μ B) ∂uniformRestriction μ K))
    (hbasebound : ∀ x∈(K\B)∪(B\K), |(∫ y,F x y ∂uniformRestriction μ B)-c|≤C) :
    let P := uniformRestriction μ K
    let Q := uniformRestriction μ B
    let δ := μ.real (B\K)/μ.real B
    |(∫ x, (∫ y,F x y ∂P) ∂P)-(∫ x, (∫ y,F x y ∂Q) ∂Q)|≤4*C*δ+4*M*δ^2 := by
  dsimp only
  let P := uniformRestriction μ K
  let Q := uniformRestriction μ B
  let δ := μ.real (B\K)/μ.real B
  let U : Ω→ℝ := fun x => ∫ y,F x y ∂P
  let W : Ω→ℝ := fun x => ∫ y,F x y ∂Q
  have hδ : 0≤δ := div_nonneg measureReal_nonneg measureReal_nonneg
  have hFirst := uniformRestriction_exchange_abs_le μ K B hK hB hV hpos hfin W hbaseK hbaseB
      c C hC (fun x hx => hbasebound x (Or.inl hx)) (fun x hx => hbasebound x (Or.inr hx))
  have hpot (x : Ω) (hx : x∈(K\B)∪(B\K)) : |U x-W x|≤2*M*δ := by
    have h := uniformRestriction_exchange_abs_le μ K B hK hB hV hpos hfin (F x) (hFK x hx) (hFB x hx)
      0 M hM (fun y hy => by simpa only [sub_zero] using hbound x hx y (Or.inl hy))
      (fun y hy => by simpa only [sub_zero] using hbound x hx y (Or.inr hy))
    exact h
  have hDiffK : IntegrableOn (fun x => U x-W x) K μ := hpotK.sub hbaseK
  have hDiffB : IntegrableOn (fun x => U x-W x) B μ := hpotB.sub hbaseB
  have hSecond := uniformRestriction_exchange_abs_le μ K B hK hB hV hpos hfin
    (fun x => U x-W x) hDiffK hDiffB 0 (2*M*δ)
    (mul_nonneg (mul_nonneg (by norm_num) hM) hδ)
    (fun x hx => by simpa only [sub_zero] using hpot x (Or.inl hx))
    (fun x hx => by simpa only [sub_zero] using hpot x (Or.inr hx))
  have hPK : ∀ (g : Ω→ℝ), IntegrableOn g K μ → Integrable g P := by
    intro g hg; unfold P uniformRestriction
    exact hg.smul_measure (ENNReal.inv_ne_top.mpr (hV.trans_ne hpos))
  have hQB : ∀ (g : Ω→ℝ), IntegrableOn g B μ → Integrable g Q := by
    intro g hg; unfold Q uniformRestriction
    exact hg.smul_measure (ENNReal.inv_ne_top.mpr hpos)
  change |(∫ x, U x ∂P)-(∫ x, W x ∂Q)|≤4*C*δ+4*M*δ^2
  change |(∫ x, W x ∂P)-(∫ x, W x ∂Q)|≤2*C*δ at hFirst
  change |(∫ x, U x-W x ∂P)-(∫ x, U x-W x ∂Q)|≤2*(2*M*δ)*δ at hSecond
  have he : (∫ x, U x ∂P)-(∫ x, W x ∂Q)=
      2*((∫ x,W x ∂P)-(∫ x,W x ∂Q))+
      ((∫ x,U x-W x ∂P)-(∫ x,U x-W x ∂Q)) := by
    rw [integral_sub (hPK U hpotK) (hPK W hbaseK),
      integral_sub (hQB U hpotB) (hQB W hbaseB)]
    change (∫ x,U x ∂Q)=(∫ x,W x ∂P) at hcross
    linarith only [hcross]
  rw [he]
  calc
    _ ≤ |2*((∫ x,W x ∂P)-(∫ x,W x ∂Q))|+
        |(∫ x,U x-W x ∂P)-(∫ x,U x-W x ∂Q)| := abs_add_le _ _
    _ ≤ 2*(2*C*δ)+2*(2*M*δ)*δ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hFirst (by norm_num)) hSecond
    _ = _ := by ring
#print axioms uniformRestriction_kernelEnergy_exchange_abs_le
end ConvexDistancePolarSharp
