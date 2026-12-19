/- SPDX-License-Identifier: MIT -/
import Stein28TwoIntervals

open MeasureTheory Set
open scoped ENNReal NNReal
namespace DistanceVarianceGini

private theorem map_restrict_rankAffine {a : ℝ} (ha : 0 < a) (b l r : ℝ) :
    Measure.map (fun u ↦ a*u+b) ((volume : Measure ℝ).restrict (Ioc l r)) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ioc (a*l+b) (a*r+b)) := by
  let f : ℝ → ℝ := fun u ↦ a*u+b
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hvol : Measure.map f volume = ENNReal.ofReal a⁻¹ • volume := by
    change Measure.map ((fun x : ℝ ↦ x+b) ∘ (fun x : ℝ ↦ a*x)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_left ha.ne',
      abs_of_pos (inv_pos.mpr ha),Measure.map_smul,map_add_right_eq_self]
  have hpre : f ⁻¹' Ioc (a*l+b) (a*r+b) = Ioc l r := by
    ext x
    simp only [mem_preimage,mem_Ioc,f,add_lt_add_iff_right,add_le_add_iff_right]
    exact ⟨fun h ↦ ⟨lt_of_mul_lt_mul_left h.1 ha.le,le_of_mul_le_mul_left h.2 ha⟩,
      fun h ↦ ⟨mul_lt_mul_of_pos_left h.1 ha,mul_le_mul_of_nonneg_left h.2 ha.le⟩⟩
  ext T hT
  rw [Measure.map_apply hf hT, Measure.restrict_apply (hf hT),
    Measure.smul_apply, Measure.restrict_apply hT, ← Measure.smul_apply,
    ← hvol, Measure.map_apply hf (hT.inter measurableSet_Ioc),preimage_inter,hpre]

def twoIntervalRegion (a h : ℝ) : Set ℝ :=
  Ioc (-a/2-h) (-h) ∪ Ioc h (a/2+h)

theorem twoIntervalRegion_map {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    Measure.map (fun u ↦ a*(u-1/2)+twoIntervalResidual h u) ranks =
      uniformLine a (twoIntervalRegion a h) := by
  let q : ℝ → ℝ := fun u ↦ a*(u-1/2)+twoIntervalResidual h u
  let k : ℝ := 1/2
  have hq : Measurable q :=
    (show Measurable (fun u : ℝ ↦ a*(u-1/2)) by fun_prop).add (twoIntervalResidual_measurable h)
  have disj : Disjoint (Ioc (0:ℝ) k) (Ioc k 1) := by
    refine Set.disjoint_left.2 fun u hu hv ↦ ?_
    exact (not_lt_of_ge hu.2) hv.1
  have hUnion : Ioc (0:ℝ) 1 = Ioc 0 k ∪ Ioc k 1 := by
    ext x
    simp only [mem_Ioc,mem_union]
    have hk0 : 0 ≤ k := by dsimp [k]; norm_num
    have hk1 : k ≤ 1 := by dsimp [k]; norm_num
    constructor
    · intro ⟨hx,hx'⟩
      by_cases hxx : x ≤ k
      · exact Or.inl ⟨hx,hxx⟩
      · exact Or.inr ⟨lt_of_not_ge hxx,hx'⟩
    · rintro (⟨hx,hx'⟩ | ⟨hx,hx'⟩)
      · exact ⟨hx,hx'.trans hk1⟩
      · exact ⟨hk0.trans_lt hx,hx'⟩
  have hlow : q =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 k)]
      (fun u ↦ a*u+(-a/2-h)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 k) measurableSet_Ioc] with u hu
    have hx : u ≤ (1/2:ℝ) := hu.2
    dsimp [q]
    rw [twoIntervalResidual,if_pos hx]
    ring
  have hhigh : q =ᵐ[(volume : Measure ℝ).restrict (Ioc k 1)]
      (fun u ↦ a*u+(-a/2+h)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc k 1) measurableSet_Ioc] with u hu
    have hx : ¬ u ≤ (1/2:ℝ) := not_le_of_gt hu.1
    dsimp [q]
    rw [twoIntervalResidual,if_neg hx]
    ring
  have disj' : Disjoint (Ioc (-a/2-h) (-h)) (Ioc h (a/2+h)) := by
    refine Set.disjoint_left.2 fun u hu hv ↦ ?_
    linarith [hu.2,hv.1]
  have hl₁ : a*0+(-a/2-h) = -a/2-h := by ring
  have hl₂ : a*k+(-a/2-h) = -h := by dsimp [k]; ring
  have hr₁ : a*k+(-a/2+h) = h := by dsimp [k]; ring
  have hr₂ : a*1+(-a/2+h) = a/2+h := by ring
  change Measure.map q ranks = _
  rw [ranks, hUnion,Measure.restrict_union disj measurableSet_Ioc,
    Measure.map_add _ _ hq,Measure.map_congr hlow,Measure.map_congr hhigh,
    map_restrict_rankAffine ha,map_restrict_rankAffine ha,hl₁,hl₂,hr₁,hr₂,
    uniformLine,twoIntervalRegion,Measure.restrict_union disj' measurableSet_Ioc,smul_add]

theorem twoInterval_region_exact {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    lineDistanceVariance (uniformLine a (twoIntervalRegion a h)) =
      a^2/18 + a*h/3 + h^2 := by
  have H : Measurable (fun u : ℝ ↦ a*(u-1/2)+twoIntervalResidual h u) :=
    (show Measurable (fun u : ℝ ↦ a*(u-1/2)) by fun_prop).add (twoIntervalResidual_measurable h)
  rw [← twoIntervalRegion_map ha hh,rankVariance_map _ H]
  exact twoInterval_rank_exact ha.le hh

end DistanceVarianceGini
#print axioms DistanceVarianceGini.twoIntervalRegion_map
#print axioms DistanceVarianceGini.twoInterval_region_exact
