/- SPDX-License-Identifier: MIT -/
import StarBodyRpowPinskerStrong
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped Topology
namespace ConvexDistancePolar

/-- Exact lower bound of the angular two-bin profile for deficit above
the threshold 1/k. Equality in this scalar problem occurs at p=δ. -/
theorem two_bin_rpow_upper_range {p k δ : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (_hk : 1 ≤ k)
    (hδ0 : 0 ≤ δ) (hδp : δ ≤ p) (hthreshold : 1 ≤ k*δ) :
    (1-δ)^(1-k)-1 ≤ p*(1-δ/p)^k+(1-p)*(1+δ/(1-p))^k-1 := by
  let q := 1-p
  let b := 1-δ
  have hq : 0 < q := by dsimp [q]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hqb : q ≤ b := by dsimp [q,b]; linarith
  have hb' : b ≤ (k-1)*δ := by dsimp [b]; nlinarith only [hthreshold]
  let f (y : ℝ) := y*(1+δ/y)^k
  let g (y : ℝ) := (1+δ/y)^(k-1)*(1-(k-1)*δ/y)
  have hfd (y : ℝ) (hy : y∈Icc q b) : HasDerivAt f (g y) y := by
    have hy' : 0 < y := hq.trans_le hy.1
    have hbase : 0 < 1+δ/y := by positivity
    have hfrac := (hasDerivAt_const y δ).div (hasDerivAt_id y) hy'.ne'
    have hlin := (hasDerivAt_const y (1:ℝ)).add hfrac
    have h1 := (Real.hasDerivAt_rpow_const (p:=k) (Or.inl hbase.ne')).comp y hlin
    have hh := (hasDerivAt_id y).mul h1
    convert hh using 1
    all_goals first | rfl | (solve | dsimp [f,g,Function.comp_def]) |
      (dsimp [f,g,Function.comp_def];
        rw [show (1+δ/y)^k=(1+δ/y)^(k-1)*(1+δ/y) by
          rw [← Real.rpow_add_one hbase.ne']; congr 1; ring];
        field_simp [hy'.ne']; ring)
  have hfmono : AntitoneOn f (Icc q b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro y hy
      exact (hfd y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hfd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have hpos : 0<y := hq.trans_le hy'.1
      have hratio : 1 ≤ (k-1)*δ/y := (le_div_iff₀ hpos).mpr (by linarith [hy'.2,hb'])
      rw [(hfd y hy').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by positivity) _)
        (sub_nonpos.mpr hratio)
  have h := hfmono (show q ∈ Icc q b from ⟨le_rfl,hqb⟩)
    (show b ∈ Icc q b from ⟨hqb,le_rfl⟩) hqb
  have hF : f b = b^(1-k) := by
    have he : 1+δ/b = b⁻¹ := by
      field_simp [hb.ne']
      dsimp [b]
      ring
    unfold f
    rw [he,Real.inv_rpow hb.le,show 1-k=(-k)+1 by ring,
      Real.rpow_add_one hb.ne',Real.rpow_neg hb.le]
    ring
  rw [hF] at h
  have ha : 0 ≤ 1-δ/p := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hlow : 0 ≤ p*(1-δ/p)^k := mul_nonneg hp.le (Real.rpow_nonneg ha _)
  dsimp [f,q,b] at h
  linarith only [h,hlow]
#print axioms two_bin_rpow_upper_range
end ConvexDistancePolar
