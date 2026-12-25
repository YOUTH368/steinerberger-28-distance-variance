/- SPDX-License-Identifier: MIT -/
import FreeInballRadiusLimit
import FreeInballCenterConstraint
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A direct quantitative bound for the scaled displacement of any free
inball center under one-tip support localization. -/
theorem freeInball_center_distance_sq
    (C:Set E) (hc:IsCompact C) (hcv:Convex ℝ C) (hne:C.Nonempty)
    (e u x:E) (he:‖e‖=1) (hu:‖u‖=1) {h D t:ℝ}
    (hh:0<h) (hD:0<D) (ht:0<t) (ht1:t≤1)
    (htD:(5+2*D)*t≤D/4)
    (hr:0≤freeInradius C) (hB:closedBall x (freeInradius C)⊆C)
    (hmin:∀ v:E, ‖v‖=1→1-(D+t)*h≤bodySupport C v)
    (hminUp:bodySupport C u≤1-(D-t)*h) (hdist:‖u-e‖≤t)
    (haway:∀ v:E, ‖v‖=1→t≤‖v-e‖→
      1-t*h≤bodySupport C v ∧ bodySupport C v≤1+t*h)
    (hbox:∀ v:E, ‖v‖=1→bodySupport C v≤1+h) :
    ‖h⁻¹•x+(D/2)•e‖^2≤(2*D*(5+2*D)+(5+2*D)^2)*t := by
  let z := h⁻¹•x
  let B := 5+2*D
  let Z := 1+D/2+t+D*t/2
  have hR := freeInradius_support_lower C hc hcv hne e he hh hD.le ht.le hmin
    (fun v hv hd => (haway v hv hd).1)
  have hconst := inscribed_center_scaled_constraints C hc hcv hne e u x he hu hh hD.le
    ht.le ht.le hr hB hR hminUp hdist hbox
  change ‖z‖≤Z ∧ ⟪e,z⟫_ℝ≤ -D/2+2*t+D*t/2+t*Z at hconst
  have hZ : Z≤2+D := by
    unfold Z
    have hm := mul_le_mul_of_nonneg_left ht1 hD.le
    linarith
  have hdot : ⟪e,z⟫_ℝ≤ -D/2+B*t := by
    have hm := mul_le_mul_of_nonneg_left hZ ht.le
    unfold B
    nlinarith only [hm,hconst.2,mul_nonneg hD.le ht.le,ht.le]
  have hdotNeg : ⟪e,z⟫_ℝ<0 := by
    change B*t≤D/4 at htD
    linarith
  have hx : x=h•z := by
    unfold z
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hxneg : ⟪e,x⟫_ℝ<0 := by
    rw [hx,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hh hdotNeg
  have hn := inscribed_center_norm_le_away C hc hcv hne e he x hr hB hxneg ht1
    (fun v hv hd => (haway v hv hd).2)
  have hnorm : ‖x‖=h*‖z‖ := by rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  rw [hnorm] at hn
  have hNorm : ‖z‖≤D/2+B*t := by
    apply le_of_mul_le_mul_left ?_ hh
    unfold B
    have hdt : 0≤D*t*h := mul_nonneg (mul_nonneg hD.le ht.le) hh.le
    have hth : 0≤t*h := mul_nonneg ht.le hh.le
    nlinarith only [hn,hR,hdt,hth]
  have hBpos : 0<B := by unfold B; positivity
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hDotMul := mul_le_mul_of_nonneg_left hdot hD.le
  have htSq : t*t≤t := by nlinarith
  have hBt := mul_le_mul_of_nonneg_left htSq (sq_nonneg B)
  change ‖z+(D/2)•e‖^2≤(2*D*B+B^2)*t
  have heNorm : ‖(D/2)•e‖=D/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤D/2),he,mul_one]
  have heInner : ⟪z,(D/2)•e⟫_ℝ=(D/2)*⟪e,z⟫_ℝ := by
    rw [real_inner_smul_right,real_inner_comm e z]
  rw [norm_add_sq_real,heNorm,heInner]
  nlinarith only [hsq,hDotMul,hBt]

/-- All attaining inball centers shift by minus half the centered
deficit along the actual outward direction, under one-tip support
localization. The family and direction may vary along any filter. -/
theorem freeInball_center_shift_of_support_localization
    {ι:Type*} {l:Filter ι} (C:ι→Set E) (h:ι→ℝ) (e x:ι→E)
    {D:ℝ} (hD:0<D)
    (hC:∀ᶠ i in l, IsCompact (C i) ∧ Convex ℝ (C i) ∧ (C i).Nonempty)
    (hp:∀ᶠ i in l, 0<h i) (he:∀ i, ‖e i‖=1)
    (hBall:∀ᶠ i in l, 0≤freeInradius (C i) ∧ closedBall (x i) (freeInradius (C i))⊆C i)
    (hmin:∀ η:ℝ, 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      1-(D+η)*h i≤bodySupport (C i) u)
    (hminUp:∀ η:ℝ, 0<η → ∀ᶠ i in l, ∃ u:E, ‖u‖=1 ∧ ‖u-e i‖≤η ∧
      bodySupport (C i) u≤1-(D-η)*h i)
    (haway:∀ ρ η:ℝ, 0<ρ → 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      ρ≤‖u-e i‖ → 1-η*h i≤bodySupport (C i) u ∧
      bodySupport (C i) u≤1+η*h i)
    (hbox:∀ᶠ i in l, ∀ v:E, ‖v‖=1→bodySupport (C i) v≤1+h i) :
    Tendsto (fun i=>‖(h i)⁻¹•x i+(D/2)•e i‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let B := 5+2*D
  let A := 2*D*B+B^2
  have hBp : 0<B := by unfold B; positivity
  have hAp : 0<A := by unfold A; positivity
  let t := min 1 (min (D/(4*B)) (ε^2/(2*(A+1))))
  have ht : 0<t := by
    unfold t
    exact lt_min zero_lt_one (lt_min (div_pos hD (by positivity)) (div_pos (by positivity) (by positivity)))
  have ht1 : t≤1 := min_le_left _ _
  have htD0 : t≤D/(4*B) := (min_le_right _ _).trans (min_le_left _ _)
  have htD : B*t≤D/4 := by
    have H := (le_div_iff₀ (by positivity : 0<4*B)).mp htD0
    nlinarith only [H]
  have htA0 : t≤ε^2/(2*(A+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have htA : A*t<ε^2 := by
    have H := (le_div_iff₀ (by positivity : 0<2*(A+1))).mp htA0
    nlinarith [ht, hε]
  filter_upwards [hC,hp,hBall,hmin t ht,hminUp t ht,haway t t ht ht,hbox] with i hCi hi hb hmi hmu haw hbo
  obtain ⟨hc,hcv,hne⟩ := hCi
  obtain ⟨u,hu,hdist,hsu⟩ := hmu
  have hs := freeInball_center_distance_sq (C i) hc hcv hne (e i) u (x i) (he i) hu hi hD ht ht1
    htD hb.1 hb.2 hmi hsu hdist haw hbo
  change ‖(h i)⁻¹•x i+(D/2)•e i‖^2≤A*t at hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hs.trans_lt htA)

end SharpMomentGeometry
#print axioms SharpMomentGeometry.freeInball_center_distance_sq
#print axioms SharpMomentGeometry.freeInball_center_shift_of_support_localization
