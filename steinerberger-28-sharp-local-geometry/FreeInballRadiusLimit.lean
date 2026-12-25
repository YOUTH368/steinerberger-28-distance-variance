/- SPDX-License-Identifier: MIT -/
import FreeInballTransfer
set_option warningAsError true
noncomputable section
open Set Metric Filter
open scoped InnerProductSpace Topology
namespace SharpMomentGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem opposite_direction_far {e u:E} (he:‖e‖=1) {ρ:ℝ} (hρ:ρ≤1)
    (hu:‖u-e‖≤ρ) : ρ≤‖-u-e‖ := by
  have hn := norm_add_le (e-u) (u+e)
  have hsum : e-u+(u+e)=(2:ℝ)•e := by rw [two_smul]; abel
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),he,mul_one,norm_sub_rev e u] at hn
  have heq : -u-e= -(u+e) := by abel
  rw [heq,norm_neg]
  linarith

/-- A general moving-axis inball asymptotic, stated solely in terms of
actual compact convex bodies and their support functions. For minimum
centered support deficit D, if the deficit is concentrated near one
attaining direction and support is asymptotically unit away from that
direction, allowing the center to vary halves the leading deficit. -/
theorem freeInradius_depth_limit_of_support_localization
    {ι:Type*} {l:Filter ι} (C:ι→Set E) (h:ι→ℝ) (e:ι→E)
    {D:ℝ} (hD:0≤D)
    (hC:∀ᶠ i in l, IsCompact (C i) ∧ Convex ℝ (C i) ∧ (C i).Nonempty)
    (hp:∀ᶠ i in l, 0<h i) (he:∀ i, ‖e i‖=1)
    (hmin:∀ η:ℝ, 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      1-(D+η)*h i≤bodySupport (C i) u)
    (hminUp:∀ η:ℝ, 0<η → ∀ᶠ i in l, ∃ u:E, ‖u‖=1 ∧ ‖u-e i‖≤η ∧
      bodySupport (C i) u≤1-(D-η)*h i)
    (haway:∀ ρ η:ℝ, 0<ρ → 0<η → ∀ᶠ i in l, ∀ u:E, ‖u‖=1 →
      ρ≤‖u-e i‖ → 1-η*h i≤bodySupport (C i) u ∧
      bodySupport (C i) u≤1+η*h i) :
    Tendsto (fun i=>(1-freeInradius (C i))/h i) l (𝓝 (D/2)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε/4
  let ρ := min (1/2:ℝ) (ε/(2*(D+1)))
  have hη : 0<η := by unfold η; positivity
  have hρ : 0<ρ := by unfold ρ; exact lt_min (by norm_num) (div_pos hε (by positivity))
  have hρ1 : ρ≤1 := by unfold ρ; exact (min_le_left _ _).trans (by norm_num)
  have hρD : D*ρ/2≤ε/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*(D+1))).mp (min_le_right (1/2:ℝ) (ε/(2*(D+1))))
    change ρ*(2*(D+1))≤ε at hh
    nlinarith [hρ.le]
  let σ := min η ρ
  have hσ : 0<σ := lt_min hη hρ
  have hση : σ≤η := min_le_left _ _
  have hσρ : σ≤ρ := min_le_right _ _
  filter_upwards [hC,hp,hmin η hη,hminUp σ hσ,haway ρ η hρ hη] with i hCi hi hmi hmu haw
  obtain ⟨hc,hcv,hne⟩ := hCi
  obtain ⟨u,hu,hdist,hsu⟩ := hmu
  have hlo := freeInradius_support_lower (C i) hc hcv hne (e i) (he i) hi hD hρ.le
    hmi (fun v hv hd => (haw v hv hd).1)
  have hopp := (haw (-u) (by simpa using hu) (opposite_direction_far (he i) hρ1 (hdist.trans hσρ))).2
  have hsu' : bodySupport (C i) u≤1-(D-η)*h i := by
    have hh := mul_le_mul_of_nonneg_right hση hi.le
    linarith
  have hhi := freeInradius_support_upper (C i) hc hcv hne (e i) u (he i) hu hsu' hopp
  have hFLo : D/2-η≤(1-freeInradius (C i))/h i := by
    apply (le_div_iff₀ hi).2
    linarith
  have hFHi : (1-freeInradius (C i))/h i≤D/2+η+D*ρ/2 := by
    apply (div_le_iff₀ hi).2
    linarith
  rw [Real.dist_eq]
  apply abs_lt.2
  constructor
  · unfold η at hFLo; linarith
  · unfold η at hFHi; linarith

end SharpMomentGeometry
#print axioms SharpMomentGeometry.opposite_direction_far
#print axioms SharpMomentGeometry.freeInradius_depth_limit_of_support_localization
