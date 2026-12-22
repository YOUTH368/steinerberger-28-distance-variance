/- SPDX-License-Identifier: MIT -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Filter
open scoped Topology

namespace ShellShiftPerturbation

/-- The constant term of the expansion is deliberately omitted: it cancels
in differences, so this residual also covers a common term t/2. -/
def remainder (V : ℕ → ℝ → ℝ) (t : ℕ → ℝ) (c b : ℝ → ℝ) (n : ℕ) (y : ℝ) :=
  V n y - ((t n)^2*c y+(t n)^3*b y)

/-- Value comparison determines the first displacement of an optimizer.
The fourth-order error must be controlled in *differences*, not just in
absolute value. Here a is half the second derivative of the leading
coefficient at r, and beta is the first derivative of the next coefficient. -/
theorem minimizer_shift_of_local_remainder
    {t x : ℕ → ℝ} {V : ℕ → ℝ → ℝ} {c b : ℝ → ℝ}
    {r a beta B K : ℝ}
    (ha : 0 < a) (hB : 0   ≤   B) (hK : 0   ≤   K)
    (ht : Tendsto t atTop (𝓝 0))
    (htpos : ∀ᶠ n in atTop, 0< t n)
    (hx : ∀ᶠ n in atTop, |x n-r|  ≤  B*t n)
    (hc : ∀ eta>0, ∃ delta>0, ∀ y, |y-r|  ≤  delta →
      |c y-c r-a*(y-r)^2|  ≤  eta*(y-r)^2)
    (hb : ∀ eta>0, ∃ delta>0, ∀ y, |y-r|  ≤  delta →
      |b y-b r-beta*(y-r)|  ≤  eta*|y-r|)
    (hcompare : ∀ᶠ n in atTop,
      V n (x n)  ≤  V n (r+(-beta/(2*a))*t n))
    (hrem : ∀ᶠ n in atTop,
      |remainder V t c b n (x n)-remainder V t c b n (r+(-beta/(2*a))*t n)|  ≤  
        K*(t n)^4*|x n-(r+(-beta/(2*a))*t n)|) :
    Tendsto (fun n => (x n-r)/t n) atTop (𝓝 (-beta/(2*a))) := by
  let h := -beta/(2*a)
  let C := B+|h|+1
  let D := B^2+|h|^2+B+|h|+1
  have hC : 0< C := by dsimp [C]; positivity
  have hD : 0< D := by dsimp [D]; positivity
  rw [Metric.tendsto_nhds]
  intro eps heps
  let eta := a*eps^2/(4*D)
  have heta : 0< eta := by dsimp [eta]; positivity
  obtain ⟨dc,hdc,hct⟩ := hc eta heta
  obtain ⟨db,hdb,hbt⟩ := hb eta heta
  let delta := min dc db
  have hdelta : 0< delta := lt_min hdc hdb
  have hsmall : ∀ᶠ n in atTop, t n< delta/C :=
    ht.eventually (gt_mem_nhds (div_pos hdelta hC))
  have hsmall2 : ∀ᶠ n in atTop, t n< a*eps^2/(4*(K+1)*C) :=
    ht.eventually (gt_mem_nhds (by positivity))
  filter_upwards [htpos,hx,hcompare,hrem,hsmall,hsmall2] with n hn hnX hcmp hr hs hs2
  let tau := t n
  let y := r+h*tau
  have htau : 0< tau := hn
  have hX : |x n-r|  ≤  B*tau := hnX
  have hY : |y-r|=|h| *tau := by
    dsimp [y]
    rw [show r+h*tau-r=h*tau by ring,abs_mul,abs_of_pos htau]
  have hX0 : |x n-r|  ≤  C*tau := hX.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg h]) htau.le)
  have hY0 : |y-r|  ≤  C*tau := by
    rw [hY]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) htau.le
  have hCtau : C*tau  ≤  delta := by
    have hh := (lt_div_iff₀ hC).mp hs
    linarith only [hh]
  have hXc : |c (x n)-c r-a*(x n-r)^2|  ≤  eta*(x n-r)^2 :=
    hct (x n) (hX0.trans (hCtau.trans (min_le_left _ _)))
  have hYc : |c y-c r-a*(y-r)^2|  ≤  eta*(y-r)^2 :=
    hct y (hY0.trans (hCtau.trans (min_le_left _ _)))
  have hXb : |b (x n)-b r-beta*(x n-r)|  ≤  eta*|x n-r| :=
    hbt (x n) (hX0.trans (hCtau.trans (min_le_right _ _)))
  have hYb : |b y-b r-beta*(y-r)|  ≤  eta*|y-r| :=
    hbt y (hY0.trans (hCtau.trans (min_le_right _ _)))
  have hXsq : (x n-r)^2  ≤  B^2*tau^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hX 2
    rw [sq_abs] at hh
    nlinarith only [hh]
  have hYsq : (y-r)^2=|h|^2*tau^2 := by
    rw [←sq_abs,hY]
    ring
  have hcl :
      a*((x n-r)^2-(y-r)^2)-eta*(B^2+|h|^2)*tau^2  ≤  c (x n)-c y := by
    have hh := mul_le_mul_of_nonneg_left hXsq heta.le
    rw [hYsq] at hYc ⊢
    nlinarith only [(abs_le.mp hXc).1,(abs_le.mp hYc).2,hh]
  have hbl :
      beta*(x n-y)-eta*(B+|h|)*tau  ≤  b (x n)-b y := by
    have hh := mul_le_mul_of_nonneg_left hX heta.le
    rw [hY] at hYb
    nlinarith only [(abs_le.mp hXb).1,(abs_le.mp hYb).2,hh]
  have hdist : |x n-y|  ≤  (B+|h|)*tau := by
    rw [show x n-y=(x n-r)-(y-r) by ring]
    have hh := abs_sub (x n-r) (y-r)
    rw [hY] at hh
    linarith only [hh,hX]
  have hcmp' : V n (x n)  ≤  V n y := hcmp
  have hrem' : |remainder V t c b n (x n)-remainder V t c b n y|  ≤  
      K*tau^4*|x n-y| := hr
  have hobj : tau^2*(c (x n)-c y)+tau^3*(b (x n)-b y)  ≤  K*tau^4*|x n-y| := by
    have hh := (abs_le.mp hrem').1
    unfold remainder at hh
    change -(K*tau^4*|x n-y|)  ≤  
      V n (x n)-(tau^2*c (x n)+tau^3*b (x n))-
        (V n y-(tau^2*c y+tau^3*b y)) at hh
    linarith only [hh,hcmp']
  have hcompSq :
      tau^2*(a*((x n-r)^2-(y-r)^2))+tau^3*beta*(x n-y) =
        a*tau^2*(x n-y)^2 := by
    dsimp [y,h]
    field_simp [ha.ne']
    ring
  have hL1 := mul_le_mul_of_nonneg_left hcl (sq_nonneg tau)
  have hL2 := mul_le_mul_of_nonneg_left hbl (pow_nonneg htau.le 3)
  have hL3 := mul_le_mul_of_nonneg_left hdist (show 0  ≤  K*tau^4 by positivity)
  have hQ : a*tau^2*(x n-y)^2  ≤  
      (eta*(B^2+|h|^2+B+|h|)+K*(B+|h|)*tau)*tau^4 := by
    nlinarith only [hL1,hL2,hL3,hobj,hcompSq]
  have hEta : eta*(B^2+|h|^2+B+|h|)  ≤  a*eps^2/4 := by
    have hh : B^2+|h|^2+B+|h|  ≤  D := by dsimp [D]; linarith
    have hh' := mul_le_mul_of_nonneg_left hh heta.le
    have he : eta*D=a*eps^2/4 := by dsimp [eta]; field_simp [hD.ne']
    exact hh'.trans_eq he
  have hRate : K*(B+|h|)*tau< a*eps^2/4 := by
    have hKC : 0<(K+1)*C := by positivity
    have hsK := (lt_div_iff₀ (by positivity : 0< 4*(K+1)*C)).mp hs2
    have hle : K*(B+|h|)  ≤  (K+1)*C := by
      apply mul_le_mul (by linarith) (by dsimp [C]; linarith)
        (by positivity) (by linarith)
    have hh := mul_le_mul_of_nonneg_right hle htau.le
    linarith only [hsK,hh]
  have hQlt : a*tau^2*(x n-y)^2< a*eps^2*tau^4 := by
    apply lt_of_le_of_lt hQ
    apply mul_lt_mul_of_pos_right _ (pow_pos htau 4)
    nlinarith only [hEta,hRate,show 0< a*eps^2 by positivity]
  have hdist2 : (x n-y)^2<(eps*tau)^2 := by
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ a*tau^2 by positivity)
    rw [show a*tau^2*(eps*tau)^2=a*eps^2*tau^4 by ring] at hh'
    exact (not_lt_of_ge hh') hQlt
  have hdist' : |x n-y|< eps*tau := by
    by_contra! hh
    have hp := pow_le_pow_left₀ (show 0  ≤  eps*tau by positivity) hh 2
    rw [sq_abs] at hp
    exact (not_lt_of_ge hp) hdist2
  rw [Real.dist_eq]
  change |(x n-r)/tau-h|< eps
  rw [show (x n-r)/tau-h=(x n-y)/tau by dsimp [y]; field_simp [htau.ne']; ring,
    abs_div,abs_of_pos htau,div_lt_iff₀ htau]
  exact hdist'

#print axioms minimizer_shift_of_local_remainder
/-- Ordinary differentiability gives the local absolute first-order
Taylor estimate used by the displacement comparison. -/
theorem derivative_local_first_taylor {f : ℝ → ℝ} {r beta : ℝ}
    (hf : HasDerivAt f beta r) :
    ∀ eta>0, ∃ delta>0, ∀ y, |y-r| ≤ delta →
      |f y-f r-beta*(y-r)| ≤ eta*|y-r| := by
  intro eta heta
  have h := hf.isLittleO.bound heta
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2,by positivity,?_⟩
  intro y hy
  have hyball : y∈Metric.ball r δ := by
    rw [Metric.mem_ball,Real.dist_eq]
    linarith only [hy,hδ]
  have hh := hsub hyball
  change ‖f y-f r-(y-r) • beta‖ ≤ eta*‖y-r‖ at hh
  simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm beta] using hh

/-- A derivative differentiable at a stationary point gives the local
quadratic remainder with half its derivative as quadratic coefficient.
Only local differentiability of the original function is used. -/
theorem derivative_local_second_taylor {f df : ℝ → ℝ} {r a : ℝ}
    (h0 : df r=0) (hdf : HasDerivAt df (2*a) r)
    (hnear : ∃ δ>0, ∀ y, |y-r| ≤ δ → HasDerivAt f (df y) y) :
    ∀ eta>0, ∃ delta>0, ∀ y, |y-r| ≤ delta →
      |f y-f r-a*(y-r)^2| ≤ eta*(y-r)^2 := by
  intro eta heta
  obtain ⟨δ1,hδ1,h1⟩ := derivative_local_first_taylor hdf eta heta
  obtain ⟨δ2,hδ2,h2⟩ := hnear
  refine ⟨min δ1 δ2,lt_min hδ1 hδ2,?_⟩
  intro y hy
  let g (z : ℝ) := f z-f r-a*(z-r)^2
  let I := Icc (r-|y-r|) (r+|y-r|)
  have hIn (z : ℝ) (hz : z∈I) : |z-r| ≤ |y-r| := by
    rw [abs_le]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hd (z : ℝ) (hz : z∈I) : HasDerivAt g (df z-2*a*(z-r)) z := by
    have hf := h2 z ((hIn z hz).trans (hy.trans (min_le_right _ _)))
    have hp : HasDerivAt (fun w : ℝ => w-r) 1 z := (hasDerivAt_id z).sub_const r
    have hpow := (hp.pow 2).const_mul a
    change HasDerivAt (fun w : ℝ => a*(w-r)^2) (a*((2:ℝ)*(z-r)^1*1)) z at hpow
    rw [show a*((2:ℝ)*(z-r)^1*1)=2*a*(z-r) by ring] at hpow
    change HasDerivAt (fun w : ℝ => f w-f r-a*(w-r)^2) _ z
    exact (hf.sub_const (f r)).sub hpow
  have hBound (z : ℝ) (hz : z∈I) : ‖deriv g z‖ ≤ eta*|y-r| := by
    rw [(hd z hz).deriv,Real.norm_eq_abs]
    have hh := h1 z ((hIn z hz).trans (hy.trans (min_le_left _ _)))
    rw [h0,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hIn z hz) heta.le)
  have hrI : r∈I := ⟨by linarith [abs_nonneg (y-r)],by linarith [abs_nonneg (y-r)]⟩
  have hyI : y∈I := ⟨by linarith [neg_abs_le (y-r)],by linarith [le_abs_self (y-r)]⟩
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt) hBound (convex_Icc _ _) hrI hyI
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hg : g r=0 := by simp [g]
  rw [hg,sub_zero] at hh
  change |g y| ≤ eta*(y-r)^2
  rw [mul_assoc,←pow_two, sq_abs] at hh
  exact hh

#print axioms derivative_local_first_taylor
#print axioms derivative_local_second_taylor

/-- Algebraic derivative of the third unscaled coefficient at the stationary
root. This statement is only coefficient algebra: identification of these
derivatives with the actual geometry uses the closed moment formulas. -/
theorem root_third_coefficient_slope_identity (r q L : ℝ) (hr : r≠0) :
    let j := r-1/2
    let k := 2*r^2-r-1
    let dj := q*(1+1/(2*r))
    let dk := q*(2*r+1+1/r)
    let dm := q*(4*r^2+3+3/r)
    let dL := -q/r
    let c2 := k-j^2-j+7/16
    let dc2 := dk-2*j*dj-dj
    (-3*j^2+5*j/2+5*k/2-7/8)*dj+(5*j/2-1/4)*dk-(3/2)*dm+
      2*dL*c2+2*L*dc2+2*L*dL =
    q*(r^2+3*r/2-43/8-129/(16*r)) := by
  dsimp only
  field_simp [hr]
  ring

/-- The second derivative coefficient at a root r coth r=3/2 in terms of r.
The identity uses coth²−csch²=1. -/
theorem root_second_coefficient_curvature_identity {r h s : ℝ}
    (hr : r≠0) (hh : r*h=3/2) (hs : s=h^2-1) :
    2*r*s*(h-r*s)=(9-4*r^2)*(4*r^2-3)/(8*r^2) := by
  have hheq : h=3/(2*r) := by
    apply (eq_div_iff (show 2*r≠0 by exact mul_ne_zero (by norm_num) hr)).mpr
    nlinarith only [hh]
  rw [hs,hheq]
  field_simp [hr]
  ring

theorem root_second_coefficient_curvature_pos {r : ℝ}
    (hr1 : 1<r) (hr2 : r<3/2) :
    0 < (9-4*r^2)*(4*r^2-3)/(8*r^2) := by
  have hr : 0<r := by linarith
  have h1 : 0<9-4*r^2 := by nlinarith only [mul_pos (show 0<3-2*r by linarith) (show 0<3+2*r by linarith)]
  have h2 : 0<4*r^2-3 := by nlinarith only [mul_pos (show 0<r-1 by linarith) (show 0<r+1 by positivity)]
  exact div_pos (mul_pos h1 h2) (by positivity)

#print axioms root_third_coefficient_slope_identity
#print axioms root_second_coefficient_curvature_identity
#print axioms root_second_coefficient_curvature_pos

end ShellShiftPerturbation
