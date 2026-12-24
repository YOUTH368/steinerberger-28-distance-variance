/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option warningAsError true
noncomputable section
open Set Metric

namespace OutwardTopGraph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def verticalFiber (K : Set (ℝ × E)) (y : E) : Set ℝ := {z | (z,y)∈K}
def top (K : Set (ℝ × E)) (y : E) : ℝ := sSup (verticalFiber K y)

omit [NormedSpace ℝ E] in
theorem compact_fiber (K : Set (ℝ × E)) (hc : IsCompact K) (y:E) :
    IsCompact (verticalFiber K y) := by
  have hEq : verticalFiber K y = Prod.fst '' (K ∩ {p : ℝ × E | p.2=y}) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z,y),⟨hz,rfl⟩,rfl⟩
    · rintro ⟨⟨a,w⟩,⟨ha,hw⟩,hz⟩
      change w=y at hw
      change a=z at hz
      subst a w
      exact ha
  rw [hEq]
  exact (hc.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

omit [NormedSpace ℝ E] in
theorem top_mem (K : Set (ℝ × E)) (hc : IsCompact K) (y:E)
    (hy : ∃ z:ℝ, (z,y)∈K) : (top K y,y)∈K :=
  (compact_fiber K hc y).sSup_mem hy

omit [NormedSpace ℝ E] in
theorem le_top_of_mem (K : Set (ℝ × E)) (hc : IsCompact K)
    {y:E} {z:ℝ} (hz : (z,y)∈K) : z≤top K y :=
  le_csSup (compact_fiber K hc y).bddAbove hz

/-- Actual upper boundary graph is concave on any convex region where
the compact convex body's vertical sections are nonempty. -/
theorem top_concaveOn (K : Set (ℝ × E)) (hc : IsCompact K)
    (hcv : Convex ℝ K) (S : Set E) (hS : Convex ℝ S)
    (hfiber : ∀ y∈S, ∃ z:ℝ, (z,y)∈K) : ConcaveOn ℝ S (top K) := by
  refine ⟨hS,?_⟩
  intro x hx y hy a b ha hb hab
  have hxT := top_mem K hc x (hfiber x hx)
  have hyT := top_mem K hc y (hfiber y hy)
  have hm := hcv hxT hyT ha hb hab
  change (a • top K x+b • top K y,a•x+b•y)∈K at hm
  exact le_top_of_mem K hc hm

/-- The Euclidean product ball encoded by its squared norm. -/
def ballSquared (r : ℝ) : Set (ℝ × E) := {p | p.1^2+‖p.2‖^2≤r^2}

omit [NormedSpace ℝ E] in
theorem vertical_zero_mem (K : Set (ℝ × E)) {r : ℝ}
    (hinner : ballSquared r ⊆ K)
    {y:E} (hy : y∈closedBall 0 r) : ((0:ℝ),y)∈K := by
  apply hinner
  change (0:ℝ)^2+‖y‖^2≤r^2
  rw [mem_closedBall,dist_zero_right] at hy
  simpa using pow_le_pow_left₀ (norm_nonneg y) hy 2

omit [NormedSpace ℝ E] in
/-- Exact upper and lower boundary heights from inner and outer ball
containment, for every vertical slice over the inner disk. -/
theorem top_sphere_sandwich (K : Set (ℝ × E)) (hc : IsCompact K)
    {r R : ℝ} (hinner : ballSquared r ⊆ K)
    (houter : K⊆ballSquared R) {y:E} (hy : y∈closedBall 0 r) :
    Real.sqrt (r^2-‖y‖^2) ≤ top K y ∧
    top K y ≤ Real.sqrt (R^2-‖y‖^2) := by
  have hy' : ‖y‖≤r := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hA : 0≤r^2-‖y‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) hy' 2)
  have hmem : (Real.sqrt (r^2-‖y‖^2),y)∈K := by
    apply hinner
    change (Real.sqrt (r^2-‖y‖^2))^2+‖y‖^2≤r^2
    rw [Real.sq_sqrt hA]
    linarith
  have hlo := le_top_of_mem K hc hmem
  have htop := houter (top_mem K hc y ⟨_,hmem⟩)
  change (top K y)^2+‖y‖^2≤R^2 at htop
  have htpos : 0≤top K y := (Real.sqrt_nonneg _).trans hlo
  have hA' : 0≤R^2-‖y‖^2 := by linarith [sq_nonneg (top K y)]
  refine ⟨hlo,(sq_le_sq₀ htpos (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt hA']
  linarith

/-- Scaled radial upper graph, with actual ordinate 1+h*z_h. -/
def radialProfile (K : Set (ℝ × E)) (h:ℝ) (θ:E) (t:ℝ) : ℝ :=
  (top K ((Real.sqrt h*t) • θ)-1)/h

theorem radial_norm_sq (h t : ℝ) (hh : 0≤h) (θ:E) (he : ‖θ‖=1) :
    ‖(Real.sqrt h*t) • θ‖^2=h*t^2 := by
  rw [norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hh]

/-- Actual normalized radial upper profile is concave, continuous and based at
the apex value one under explicit inner/outer product ball and apex assumptions. -/
theorem radial_profile_data [FiniteDimensional ℝ E]
    (K : Set (ℝ × E)) (hc : IsCompact K) (hcv : Convex ℝ K)
    {h T:ℝ} (hh : 0<h) (hh1 : h≤1/2)
    (hsafe : h*T^2 < (1-h)^2)
    (hinner : ballSquared (1-h) ⊆ K)
    (houter : K⊆ballSquared (1+h))
    (hapex : (1+h,(0:E))∈K) (θ:E) (he : ‖θ‖=1) :
    ConcaveOn ℝ (Icc 0 T) (radialProfile K h θ) ∧
    ContinuousOn (radialProfile K h θ) (Icc 0 T) ∧
    radialProfile K h θ 0=1 ∧
    ∀ t∈Icc 0 T, |radialProfile K h θ t|≤1+2*T^2 := by
  let S := closedBall (0:E) (1-h)
  let Y : ℝ → E := fun t => (Real.sqrt h*t) • θ
  have hr : 0<1-h := by linarith
  have htopconc : ConcaveOn ℝ S (top K) :=
    top_concaveOn K hc hcv S (convex_closedBall _ _) fun y hy =>
      ⟨0,vertical_zero_mem K hinner hy⟩
  have hY (t:ℝ) (ht:t∈Icc 0 T) : Y t∈ball (0:E) (1-h) := by
    rw [mem_ball,dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    rw [radial_norm_sq h t hh.le θ he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hh.le).trans_lt hsafe
  have hYclosed (t:ℝ) (ht:t∈Icc 0 T) : Y t∈S := ball_subset_closedBall (hY t ht)
  refine ⟨⟨convex_Icc _ _,?_⟩,?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab
    have hm := htopconc.2 (hYclosed x hx) (hYclosed y hy) ha hb hab
    simp only [smul_eq_mul] at hm
    have hlin : a • Y x+b • Y y=Y (a*x+b*y) := by
      dsimp [Y]
      rw [smul_smul,smul_smul,←add_smul]
      congr 1
      ring
    rw [hlin] at hm
    simp only [radialProfile,smul_eq_mul]
    change a*((top K (Y x)-1)/h)+b*((top K (Y y)-1)/h)≤
      (top K (Y (a*x+b*y))-1)/h
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    apply (div_le_div_iff_of_pos_right hh).2
    nlinarith only [hm,hab]
  · have hcont := htopconc.continuousOn_interior
    have hYcont : Continuous Y := by unfold Y; fun_prop
    have hmaps : MapsTo Y (Icc 0 T) (interior S) :=
      fun t ht => ball_subset_interior_closedBall (hY t ht)
    exact ((hcont.comp hYcont.continuousOn hmaps).sub continuousOn_const).div_const _
  · have hlo := le_top_of_mem K hc hapex
    have hhi := houter (top_mem K hc (0:E) ⟨_,hapex⟩)
    change (top K (0:E))^2+‖(0:E)‖^2≤(1+h)^2 at hhi
    have htop : top K (0:E)=1+h := by
      have htpos : 0≤top K (0:E) := by linarith
      apply le_antisymm _ hlo
      simp only [norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at hhi
      exact (sq_le_sq₀ htpos (by linarith)).mp hhi
    simp [radialProfile,htop,hh.ne']
  · intro t ht
    have hYmem := hYclosed t ht
    obtain ⟨hlo,hhi⟩ := top_sphere_sandwich K hc hinner houter hYmem
    rw [radial_norm_sq h t hh.le θ he] at hlo hhi
    have hnorm : ‖Y t‖^2=h*t^2 := radial_norm_sq h t hh.le θ he
    have hsA : 0≤(1-h)^2-h*t^2 := by
      have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hh.le
      linarith
    let s := Real.sqrt ((1-h)^2-h*t^2)
    have hs0 : 0≤s := Real.sqrt_nonneg _
    have hs2 : s^2=(1-h)^2-h*t^2 := Real.sq_sqrt hsA
    have hsle : s≤1-h := by
      apply (sq_le_sq₀ hs0 hr.le).mp
      rw [hs2]
      nlinarith
    have hprod : (1-h-s)*(1-h+s)=h*t^2 := by nlinarith only [hs2]
    have hden : 1/2≤1-h+s := by linarith
    have hbound := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hsle)
    have hlow : 1-h-2*h*t^2≤s := by nlinarith only [hprod,hbound]
    have hupper : Real.sqrt ((1+h)^2-h*t^2)≤1+h := by
      have hhA : 0≤(1+h)^2-h*t^2 := by nlinarith only [hsA,hh]
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
      rw [Real.sq_sqrt hhA]
      nlinarith
    rw [abs_le]
    change -(1+2*T^2) ≤ (top K (Y t)-1)/h ∧
      (top K (Y t)-1)/h ≤ 1+2*T^2
    have hts := pow_le_pow_left₀ ht.1 ht.2 2
    have hts' := mul_le_mul_of_nonneg_left hts hh.le
    constructor
    · apply (le_div_iff₀ hh).2
      nlinarith only [hlow,hlo,hts']
    · apply (div_le_iff₀ hh).2
      nlinarith only [hhi,hupper,mul_nonneg hh.le (sq_nonneg T)]

end OutwardTopGraph
#print axioms OutwardTopGraph.top_concaveOn
#print axioms OutwardTopGraph.top_sphere_sandwich
#print axioms OutwardTopGraph.radial_profile_data
