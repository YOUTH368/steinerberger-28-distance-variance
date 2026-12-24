/- SPDX-License-Identifier: MIT -/
import OutwardLocalizedProductDefect
import SymmetricConeMoments
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal Interval
namespace OutwardTopGraph
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive axial part of the actual symmetric difference consumes at
most half its weighted Haar mass, without needing a null-hyperplane argument. -/
theorem symmetric_product_positive_half_budget
    (K:Set (ℝ×E)) (hc:IsCompact K) (hsym:∀ p∈K,-p∈K)
    {h:ℝ} (hh:0<h) (hh1:h≤1/2) (houter:K⊆ballSquared (1+h)) :
    2*(∫ p:ℝ×E in ((K\ballSquared 1)∪(ballSquared 1\K))∩{p:ℝ×E|0<p.1},
      |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)))≤
    ∫ p:ℝ×E in (K\ballSquared 1)∪(ballSquared 1\K),
      |p.1^2+‖p.2‖^2-1| ∂((volume:Measure ℝ).prod (volume:Measure E)) := by
  let μ := (volume:Measure ℝ).prod (volume:Measure E)
  let B := ballSquared (E:=E) 1
  let S := (K\B)∪(B\K)
  let U := S∩{p:ℝ×E|0<p.1}
  let N := (fun p:ℝ×E=> -p) ⁻¹' U
  let f : ℝ×E→ℝ := fun p=>|p.1^2+‖p.2‖^2-1|
  have hBm : MeasurableSet B := (compact_ballSquared 1 zero_le_one).isClosed.measurableSet
  have hSm : MeasurableSet S := (hc.isClosed.measurableSet.diff hBm).union (hBm.diff hc.isClosed.measurableSet)
  have hUm : MeasurableSet U := hSm.inter (measurableSet_lt measurable_const measurable_fst)
  have hMP : MeasurePreserving (fun p:ℝ×E=> -p) μ μ := by
    exact (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.prod
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
  have hMe := (MeasurableEquiv.neg (ℝ×E)).measurableEmbedding
  have hNm : MeasurableSet N := hUm.preimage hMP.measurable
  have hKsym : ∀ p:ℝ×E,-p∈K ↔ p∈K := by
    intro p
    constructor
    · intro hp; simpa only [neg_neg] using hsym (-p) hp
    · exact hsym p
  have hSsym : ∀ p:ℝ×E,-p∈S ↔ p∈S := by
    intro p
    unfold S B
    simp only [mem_union,Set.mem_sdiff,hKsym,ballSquared_neg_mem_iff]
  have hUsub : U⊆S := inter_subset_left
  have hNsub : N⊆S := fun p hp=>(hSsym p).1 hp.1
  have hDis : Disjoint U N := by
    rw [Set.disjoint_left]
    intro p hp hn
    have hu : 0<p.1 := hp.2
    have hm : 0<(-p).1 := hn.2
    change 0< -p.1 at hm
    linarith
  have hSbox : S⊆Icc (-2:ℝ) 2 ×ˢ closedBall (0:E) 2 := by
    intro p hp
    have hsum : p.1^2+‖p.2‖^2≤(1+h)^2 := by
      rcases hp with H|H
      · exact houter H.1
      · have hb : p.1^2+‖p.2‖^2≤(1:ℝ)^2 := H.1
        nlinarith [sq_nonneg h]
    have hsum4 : p.1^2+‖p.2‖^2≤4 := by nlinarith only [hsum,hh,hh1,mul_nonneg (show 0≤1-h by linarith) (show 0≤3+h by linarith)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · by_contra! hn; nlinarith [sq_nonneg ‖p.2‖]
    · by_contra! hn; nlinarith [sq_nonneg ‖p.2‖]
    · rw [mem_closedBall,dist_zero_right]
      by_contra! hn; nlinarith [sq_nonneg p.1]
  have hfin : μ S≠∞ := by
    apply measure_ne_top_of_subset hSbox
    unfold μ
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_closedBall_lt_top.ne
  have hfC : Continuous f := by unfold f; fun_prop
  let _ : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have hInt : IntegrableOn f S μ := Integrable.of_bound hfC.aestronglyMeasurable 9 (by
    filter_upwards [ae_restrict_mem hSm] with p hp
    rcases hSbox hp with ⟨h1,h2⟩
    have ha : |p.1|≤2 := abs_le.mpr h1
    have h2' : ‖p.2‖≤2 := by simpa only [mem_closedBall,dist_zero_right] using h2
    have hp1 := pow_le_pow_left₀ (abs_nonneg p.1) ha 2
    rw [sq_abs] at hp1
    have hp2 := pow_le_pow_left₀ (norm_nonneg p.2) h2' 2
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖])
  have hfNeg (p:ℝ×E) : f (-p)=f p := by
    change |(-p.1)^2+‖-p.2‖^2-1|=|p.1^2+‖p.2‖^2-1|
    rw [neg_sq,norm_neg]
  have hEq : (∫ p in N,f p ∂μ)=∫ p in U,f p ∂μ := by
    have h := hMP.setIntegral_preimage_emb hMe f U
    change (∫ p in N,f (-p) ∂μ)=∫ p in U,f p ∂μ at h
    simpa only [hfNeg] using h
  change 2*(∫ p in U,f p ∂μ)≤∫ p in S,f p ∂μ
  calc
    _ = (∫ p in U,f p ∂μ)+(∫ p in N,f p ∂μ) := by rw [hEq]; ring
    _ = ∫ p in U∪N,f p ∂μ := (setIntegral_union hDis hNm (hInt.mono_set hUsub) (hInt.mono_set hNsub)).symm
    _ ≤ _ := setIntegral_mono_set hInt (ae_of_all _ fun _=>abs_nonneg _) (ae_of_all _ fun _ hx=>union_subset hUsub hNsub hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Upper horizontal fiber segments lie entirely in the positive axial half
whenever the fixed scaled transverse disk lies in the inner-ball projection. -/
theorem vertical_segment_in_positive_diff
    (K:Set (ℝ×E)) (hc:IsCompact K) (hcv:Convex ℝ K)
    {h R:ℝ} (hh:0<h) (hh1:h≤1/2)
    (hsafe:h*R^2<(1-h)^2)
    (hinner:ballSquared (1-h)⊆K) (houter:K⊆ballSquared (1+h))
    {y:E} (hy:y∈closedBall 0 (Real.sqrt h*R))
    {z:ℝ} (hz:z∈Ioc (min (Real.sqrt (1-‖y‖^2)) (top K y))
      (max (Real.sqrt (1-‖y‖^2)) (top K y))) :
    (z,y)∈((K\ballSquared 1)∪(ballSquared 1\K))∩{p:ℝ×E|0<p.1} := by
  have hyN : ‖y‖≤Real.sqrt h*R := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hy2 := pow_le_pow_left₀ (norm_nonneg y) hyN 2
  rw [mul_pow,Real.sq_sqrt hh.le] at hy2
  have hyStrict : ‖y‖^2<(1-h)^2 := hy2.trans_lt hsafe
  have hyin : y∈closedBall 0 (1-h) := by
    rw [mem_closedBall,dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg y) (by linarith)).mp hyStrict.le
  have hy1 : ‖y‖≤1 := by
    have h := (sq_le_sq₀ (norm_nonneg y) (by linarith : 0≤1-h)).mp hyStrict.le
    linarith
  have h0 := vertical_zero_mem K hinner hyin
  refine ⟨vertical_segment_in_symmetric_difference K hc hcv h0 hy1 z hz,?_⟩
  obtain ⟨hlo,_⟩ := top_sphere_sandwich K hc hinner houter hyin
  have htop : 0≤top K y := (Real.sqrt_nonneg _).trans hlo
  have hbot : 0≤Real.sqrt (1-‖y‖^2) := Real.sqrt_nonneg _
  exact (le_min hbot htop).trans_lt hz.1

end OutwardTopGraph
#print axioms OutwardTopGraph.symmetric_product_positive_half_budget
#print axioms OutwardTopGraph.vertical_segment_in_positive_diff
