import Dim6RadialTerm
import Dim6Coeffs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

set_option warningAsError true

section
open scoped BigOperators
namespace Stein28Even

/-- Positive coefficients certify positivity on the closed interval after a
homogeneous Möbius substitution. The identity is a separate algebraic premise. -/
theorem positive_of_mobius (P : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (N : ℕ) (c : ℕ → ℝ) (hc : ∀ i ≤ N, 0 < c i)
    (hpoly : ∀ x : ℝ, a ≤ x → x ≤ b →
      P x * (b-a)^N =
        ∑ i ∈ Finset.range (N+1), c i * (x-a)^i * (b-x)^(N-i)) :
    ∀ x : ℝ, a ≤ x → x ≤ b → 0 < P x := by
  intro x hax hxb
  have hnon (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      0 ≤ c i * (x-a)^i * (b-x)^(N-i) := by
    exact mul_nonneg (mul_nonneg (hc i (by
      have := Finset.mem_range.mp hi
      omega)).le (pow_nonneg (sub_nonneg.mpr hax) _)) (pow_nonneg (sub_nonneg.mpr hxb) _)
  have hsum : 0 < ∑ i ∈ Finset.range (N+1), c i * (x-a)^i * (b-x)^(N-i) := by
    by_cases hb : x = b
    · subst x
      apply Finset.sum_pos' hnon
      refine ⟨N, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (hc N le_rfl) (pow_pos (sub_pos.mpr hab) _)
    · apply Finset.sum_pos' hnon
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact mul_pos (hc 0 (Nat.zero_le _)) (pow_pos (sub_pos.mpr (lt_of_le_of_ne hxb hb)) _)
  rw [← hpoly x hax hxb] at hsum
  exact pos_of_mul_pos_left hsum (pow_nonneg (sub_nonneg.mpr hab.le) _)

/-- Relative coefficient tail bound used beyond the truncation. -/
theorem angular_ratio_upper (d j : ℝ) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hjd : d-1 ≤ 2*j) :
    |(2*j-1)*(2*j-d+1)/(2*(d+2*j)*(j+1))| ≤ (j/(j+1))^2 := by
  have hden : 0 < 2*(d+2*j)*(j+1) := by positivity
  have hj1 : 0 < j+1 := by linarith
  have hn : 0 ≤ (2*j-1)*(2*j-d+1) :=
    mul_nonneg (by linarith) (by linarith)
  rw [abs_div, abs_of_nonneg hn, abs_of_pos hden, div_pow]
  apply (div_le_div_iff₀ hden (sq_pos_of_pos hj1)).2
  have hh : 0 ≤ (d-1)*(4*j^2+j-1) :=
    mul_nonneg (sub_nonneg.mpr hd) (by nlinarith [sq_nonneg j])
  nlinarith [mul_nonneg hh hj1.le, mul_nonneg (show 0 ≤ 2*j by linarith) hj1.le]

/-- Induction from the paper's recurrence-majorant inequality. The index is
the offset from the first omitted coefficient, not its absolute index. -/
theorem angular_tail_term_bound (v : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hrec : ∀ j, |v (j+1)| ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2) :
    ∀ j, |v j| ≤ |v 0| * (N:ℝ)^2 / ((N+j:ℕ):ℝ)^2 := by
  intro j
  induction j with
  | zero =>
    have h : (N:ℝ) ≠ 0 := by positivity
    simp only [Nat.add_zero]
    field_simp
    exact le_rfl
  | succ j ih =>
    have h1 : (((N+j:ℕ):ℝ)) ≠ 0 := by positivity
    have h2 : (((N+j+1:ℕ):ℝ)) ≠ 0 := by positivity
    calc
      _ ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2 := hrec j
      _ ≤ (|v 0| * (N:ℝ)^2 / ((N+j:ℕ):ℝ)^2) *
          (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2 := mul_le_mul_of_nonneg_right ih (sq_nonneg _)
      _ = _ := by
        simp only [Nat.add_assoc]
        field_simp

/-- Integral-test bound using only a telescoping finite majorant. -/
theorem inverse_square_tail (N : ℕ) (hN : 2 ≤ N) :
    Summable (fun j : ℕ => 1 / ((N:ℝ)+j)^2) ∧
      (∑' j : ℕ, 1 / ((N:ℝ)+j)^2) ≤ 1 / ((N:ℝ)-1) := by
  have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hnon (j : ℕ) : 0 ≤ 1 / ((N:ℝ)+j)^2 := by positivity
  have hstep (j : ℕ) :
      1 / ((N:ℝ)+j)^2 ≤ 1 / ((N:ℝ)+j-1) - 1 / ((N:ℝ)+j) := by
    have hx : 0 < (N:ℝ)+j := by positivity
    have hy : 0 < (N:ℝ)+j-1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have he : 1 / ((N:ℝ)+j-1) - 1 / ((N:ℝ)+j) =
        1 / (((N:ℝ)+j-1)*((N:ℝ)+j)) := by field_simp; ring
    rw [he]
    exact one_div_le_one_div_of_le (mul_pos hy hx) (by nlinarith)
  have hfin (m : ℕ) : (∑ j ∈ Finset.range m, 1 / ((N:ℝ)+j)^2) ≤
      1 / ((N:ℝ)-1) - 1 / ((N:ℝ)+m-1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih (hstep m)).trans_eq ?_
      push_cast
      ring_nf
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m, 1 / ((N:ℝ)+j)^2) ≤ 1 / ((N:ℝ)-1) :=
    (hfin m).trans (sub_le_self _ (by
      have : 0 ≤ (N:ℝ)+m-1 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
      positivity))
  exact ⟨summable_of_sum_range_le hnon hsum, Real.tsum_le_of_sum_range_le hnon hsum⟩

/-- The three pieces of an even-dimensional sign certificate suffice for
uniqueness once a geometric proof localizes every minimizer to a zero of F. -/
theorem eq_of_window_sign_certificate {F : ℝ → ℝ} {a b hi x y : ℝ}
    (hneg : ∀ t ∈ Set.Icc 0 a, F t < 0)
    (hpos : ∀ t ∈ Set.Icc b hi, 0 < F t)
    (hmono : StrictMonoOn F (Set.Icc a b))
    (hx : x ∈ Set.Icc 0 hi) (hy : y ∈ Set.Icc 0 hi)
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 hi) (hFt : F t = 0) :
      t ∈ Set.Icc a b := by
    constructor
    · by_contra H
      have h := hneg t ⟨ht.1, (lt_of_not_ge H).le⟩
      linarith
    · by_contra H
      have h := hpos t ⟨(lt_of_not_ge H).le, ht.2⟩
      linarith
  exact hmono.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

def angularCoef (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoef d j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-(d:ℚ)+1) /
      (2*((d:ℚ)+2*(j:ℚ))*((j:ℚ)+1)))

theorem six_angular_tail_certificate :
    |angularCoef 6 21| * (441/20 : ℚ) < 1/100000000 ∧
    (∑ j ∈ Finset.range 21, |angularCoef 6 j|) + (1/100000000 : ℚ) < 2 := by
  decide +kernel

#print axioms six_angular_tail_certificate

theorem angular_tail_tsum_bound (v : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N)
    (hrec : ∀ j, |v (j+1)| ≤ |v j| * (((N+j:ℕ):ℝ)/((N+j+1:ℕ):ℝ))^2) :
    Summable (fun j => |v j|) ∧
      (∑' j, |v j|) ≤ |v 0| * (N:ℝ)^2 / ((N:ℝ)-1) := by
  let C := |v 0| * (N:ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hs,hb⟩ := inverse_square_tail N hN
  have hmaj (j : ℕ) : |v j| ≤ C * (1/((N:ℝ)+j)^2) := by
    have h := angular_tail_term_bound v N (by omega) hrec j
    push_cast at h
    simpa [C, div_eq_mul_inv] using h
  have hSc := hs.mul_left C
  have hSv : Summable (fun j => |v j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg (v j)) hmaj hSc
  refine ⟨hSv, (hSv.tsum_le_tsum hmaj hSc).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by simp [C, div_eq_mul_inv])

/-- The d=6 coefficient tail is certified for the numerical recurrence,
independently of whether that recurrence represents a geometric integral. -/
theorem six_angular_tail_absolute :
    Summable (fun j : ℕ => |(angularCoef 6 (21+j) : ℝ)|) ∧
      (∑' j : ℕ, |(angularCoef 6 (21+j) : ℝ)|) < 1/100000000 := by
  let v (j : ℕ) := (angularCoef 6 (21+j) : ℝ)
  have hr (j : ℕ) : |v (j+1)| ≤
      |v j| * (((21+j:ℕ):ℝ)/((21+j+1:ℕ):ℝ))^2 := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have h := angular_ratio_upper (6:ℝ) (((21+j:ℕ):ℝ)) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
    have he : v (j+1) = v j *
      ((2*(((21+j:ℕ):ℝ))-1)*(2*(((21+j:ℕ):ℝ))-6+1) /
        (2*(6+2*(((21+j:ℕ):ℝ)))*((((21+j:ℕ):ℝ))+1))) := by
      dsimp [v]
      rw [show 21+(j+1) = (21+j)+1 by omega, angularCoef]
      push_cast
      norm_num
    rw [he, abs_mul]
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (v j))
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨hS,hT⟩ := angular_tail_tsum_bound v 21 (by decide) hr
  have hrat : |v 0| * (441/20 : ℝ) < 1/100000000 := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 six_angular_tail_certificate.1
    push_cast at hh
    simpa [v] using hh
  refine ⟨hS, hT.trans_lt ?_⟩
  norm_num at hT ⊢
  nlinarith

#print axioms six_angular_tail_absolute
#print axioms angular_tail_tsum_bound
#print axioms inverse_square_tail
#print axioms eq_of_window_sign_certificate

#print axioms positive_of_mobius
#print axioms angular_ratio_upper
#print axioms angular_tail_term_bound
end Stein28Even

end

section

open Set
noncomputable section
namespace VarianceDSix

theorem angularCoeffSix_eq_even (n : ℕ) : angularCoeffSix n = Stein28Even.angularCoef 6 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [angularCoeffSix,Stein28Even.angularCoef,ih]
    congr 1
    have H : 0 < (12+4*(n:ℚ))*((n:ℚ)+1) := by positivity
    have H' : 0 < 2*(6+2*(n:ℚ))*((n:ℚ)+1) := by positivity
    norm_num only [Nat.cast_ofNat]
    field_simp [H.ne',H'.ne']
    ring

def sixC (j : ℕ) : ℝ := (angularCoeffSix j:ℝ)

theorem sixC_abs_summable : Summable (fun j => |sixC j|) := by
  apply (summable_nat_add_iff 21).mp
  simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute.1

theorem sixC_abs_tsum_bound : (∑' j, |sixC j|) < 2 := by
  have htail : (∑' j : ℕ, |sixC (j+21)|)<1/100000000 := by
    simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute.2
  have hfin := (Rat.cast_lt (K:=ℝ)).2 Stein28Even.six_angular_tail_certificate.2
  push_cast at hfin
  rw [← sixC_abs_summable.sum_add_tsum_nat_add 21]
  have hfin' : (∑ j ∈ Finset.range 21, |sixC j|)+(1/100000000:ℝ)<2 := by
    simpa only [sixC,angularCoeffSix_eq_even] using hfin
  linarith only [htail,hfin']

def seriesW (t : ℝ) := ∑' j : ℕ, sixC j * radialWTerm j t
def seriesJ (t : ℝ) := ∑' j : ℕ, sixC j * radialJTerm j t
def seriesJD (t : ℝ) := ∑' j : ℕ, sixC j * radialJDTerm j t
def truncW (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialWTerm j t
def truncJ (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialJTerm j t
def truncJD (t : ℝ) := ∑ j ∈ Finset.range 21, sixC j * radialJDTerm j t

theorem sixC_summable_mul (u : ℕ → ℝ) {M : ℝ} (h : ∀ j, |u j|≤M) :
    Summable (fun j => |sixC j*u j|) := by
  refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) (sixC_abs_summable.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem sixC_tsum_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑' j, sixC j*u j| ≤ 2*M := by
  have hs := sixC_summable_mul u h
  have hh : (∑' j, |sixC j*u j|) ≤ ∑' j, |sixC j| *M :=
    hs.tsum_le_tsum (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
      (sixC_abs_summable.mul_right M)
  rw [tsum_mul_right] at hh
  exact ((by simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
      Summable (fun j => ‖sixC j*u j‖)) : |∑' j, sixC j*u j| ≤ ∑' j, |sixC j*u j|).trans hh).trans
    (mul_le_mul_of_nonneg_right sixC_abs_tsum_bound.le hM)

theorem sixC_finite_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑ j ∈ Finset.range 21, sixC j*u j| ≤ 2*M := by
  have h₀ : (∑ j ∈ Finset.range 21, |sixC j|) ≤ ∑' j, |sixC j| :=
    sixC_abs_summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range 21, |sixC j*u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 21, |sixC j| *M := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h₀.trans sixC_abs_tsum_bound.le) hM

theorem sixC_tail_envelope (u : ℕ → ℝ) {M K : ℝ} (hM : ∀ j, |u j|≤M)
    (hK : 0 ≤ K) (hk : ∀ j, |u (j+21)| ≤ K) :
    |(∑' j, sixC j*u j) - (∑ j ∈ Finset.range 21, sixC j*u j)| ≤ K/100000000 := by
  have htail : Summable (fun j : ℕ => |sixC (j+21)|) ∧
      (∑' j : ℕ, |sixC (j+21)|)<1/100000000 := by
    simpa only [sixC,angularCoeffSix_eq_even,add_comm] using Stein28Even.six_angular_tail_absolute
  have hs := (sixC_summable_mul u hM).of_abs
  rw [← hs.sum_add_tsum_nat_add 21,add_sub_cancel_left]
  have hn : Summable (fun j : ℕ => ‖sixC (j+21)*u (j+21)‖) := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (htail.1.mul_right K)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
  calc
    _ ≤ ∑' j : ℕ, ‖sixC (j+21)*u (j+21)‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, |sixC (j+21)| *K := hn.tsum_le_tsum (fun j => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)) (htail.1.mul_right _)
    _ ≤ _ := by rw [tsum_mul_right]; linarith only [mul_le_mul_of_nonneg_right htail.2.le hK]

theorem seriesW_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesW (t^5*seriesJ t) t := by
  have hS := sixC_abs_summable.mul_right 72
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖sixC j*(x^5*radialJTerm j x)‖ ≤ |sixC j| *72 := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := mul_le_mul (show x^5≤1 by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 5)
      (radialJTerm_bound j hx.1.le hx.2.le) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hw := (sixC_summable_mul (fun j => radialWTerm j t) (fun j => by
    have h := radialWTerm_nonneg_le j ht.1.le ht.2.le
    rw [abs_of_nonneg h.1]; exact h.2)).of_abs
  have H := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialWTerm_deriv j x).const_mul (sixC j)) hB ht hw ht
  have he : (∑' j : ℕ, sixC j*(t^5*radialJTerm j t)) = t^5*seriesJ t := by
    rw [seriesJ, ← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [he] at H
  exact H

theorem seriesJ_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesJ (seriesJD t) t := by
  have hS := sixC_abs_summable.mul_right 1080
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖sixC j*radialJDTerm j x‖ ≤ |sixC j| *1080 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJDTerm_bound j hx.1.le hx.2.le) (abs_nonneg _)
  have hj := (sixC_summable_mul (fun j => radialJTerm j t)
    (fun j => radialJTerm_bound j ht.1.le ht.2.le)).of_abs
  exact hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialJTerm_deriv j x).const_mul (sixC j)) hB ht hj ht


theorem truncW_deriv (t : ℝ) : HasDerivAt truncW (t^5*truncJ t) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range 21)
    (fun j _ => (radialWTerm_deriv j t).const_mul (sixC j))
  unfold truncW truncJ
  convert h using 1 <;> try rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem truncJ_deriv (t : ℝ) : HasDerivAt truncJ (truncJD t) t := by
  exact HasDerivAt.fun_sum (u:=Finset.range 21)
    (fun j _ => (radialJTerm_deriv j t).const_mul (sixC j))

theorem series_trunc_envelopes {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |seriesW t| ≤ 2 ∧ |truncW t| ≤ 2 ∧ |seriesJ t| ≤ 144 ∧
    |truncJ t| ≤ 144 ∧ |truncJD t| ≤ 2160 ∧
    |seriesW t-truncW t| ≤ 1/100000000 ∧ |seriesJ t-truncJ t| ≤ 1/1000000 ∧
    |seriesJD t-truncJD t| ≤ 2/1000000 := by
  have hW (j : ℕ) : |radialWTerm j t|≤1 := by
    have h := radialWTerm_nonneg_le j ht₀ ht₁
    rw [abs_of_nonneg h.1]; exact h.2
  have hJ (j : ℕ) := radialJTerm_bound j ht₀ ht₁
  have hJD (j : ℕ) := radialJDTerm_bound j ht₀ ht₁
  have hd (j : ℕ) := radialJDTerm_tail_bound (j+21) (by omega) ht₀ ht₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [seriesW] using sixC_tsum_envelope _ (by norm_num) hW
  · simpa [truncW] using sixC_finite_envelope _ (by norm_num) hW
  · simpa only [seriesJ,show (2:ℝ)*72=144 by norm_num] using sixC_tsum_envelope _ (by norm_num) hJ
  · simpa only [truncJ,show (2:ℝ)*72=144 by norm_num] using sixC_finite_envelope _ (by norm_num) hJ
  · simpa only [truncJD,show (2:ℝ)*1080=2160 by norm_num] using sixC_finite_envelope _ (by norm_num) hJD
  · simpa [seriesW,truncW] using sixC_tail_envelope _ hW (by norm_num) (fun j => hW (j+21))
  · exact (sixC_tail_envelope _ hJ (by norm_num) (fun j => hJ (j+21))).trans (by norm_num)
  · exact (sixC_tail_envelope _ hJD (by norm_num) hd).trans (by norm_num)

#print axioms truncW_deriv
#print axioms truncJ_deriv
#print axioms series_trunc_envelopes

#print axioms sixC_abs_tsum_bound
#print axioms sixC_finite_envelope
#print axioms sixC_tail_envelope
#print axioms seriesW_deriv
#print axioms seriesJ_deriv
end VarianceDSix

end
end

section

noncomputable section
namespace VarianceDSix

def varianceNumeratorUser (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (3/2)*(1-t^8)*(1-t^6)^3-(W t)^2

def stationBase (t : ℝ) : ℝ :=
  (1-t^6)*((3/2)*(-8*t^2*(1-t^6)^3-18*(1-t^8)*(1-t^6)^2)) +
    26*((3/2)*(1-t^8)*(1-t^6)^3)

def stationF (W J : ℝ → ℝ) (t : ℝ) : ℝ :=
  stationBase t - 2*(1-t^6)*W t*J t - 26*(W t)^2

theorem varianceNumeratorUser_deriv (W J : ℝ → ℝ) {t : ℝ}
    (hW : HasDerivAt W (t^5*J t) t) :
    HasDerivAt (varianceNumeratorUser W)
      (t^5*((3/2)*(-8*t^2*(1-t^6)^3-18*(1-t^8)*(1-t^6)^2)-2*W t*J t)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 8)
  have b := HasDerivAt.pow (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 6)) 3
  have h := (HasDerivAt.const_mul (3/2:ℝ) (HasDerivAt.mul a b)).sub (hW.pow 2)
  convert h using 1 <;> try rfl
  · funext x
    simp only [varianceNumeratorUser,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq]
    ring
  · norm_num [Pi.pow_apply,Pi.sub_apply]
    ring

theorem stationF_deriv (W J : ℝ → ℝ) {t j f₀ : ℝ}
    (hW : HasDerivAt W (t^5*J t) t) (hJ : HasDerivAt J j t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    HasDerivAt (stationF W J) (f₀-40*t^5*W t*J t-
      2*(1-t^6)*(t^5*(J t)^2+W t*j)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 6)
  have h := (hF₀.sub (HasDerivAt.mul (HasDerivAt.mul (HasDerivAt.const_mul 2 a) hW) hJ)).sub (HasDerivAt.const_mul 26 (hW.pow 2))
  convert h using 1 <;> try rfl
  norm_num [Pi.pow_apply,Pi.sub_apply]
  ring

theorem abs_mul_sub_bound {a b c d A D ε δ : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ D) (hab : |a-c| ≤ ε) (hbd : |b-d| ≤ δ)
    (_hA : 0 ≤ A) (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε) :
    |a*b-c*d| ≤ A*δ+ε*D := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  gcongr

theorem six_station_approx_real (W J WT JT : ℝ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hWT : |WT t| ≤ 2) (hJT : |JT t| ≤ 144)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000) :
    |stationF W J t-stationF WT JT t| ≤ 1/1000 := by
  have hc : 0 ≤ 1-t^6 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 6)
  have hc' : 1-t^6 ≤ 1 := by linarith [pow_nonneg ht₀ 6]
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hW hWT hWTail hWTail (by norm_num) (by norm_num) (by norm_num)
  have he : stationF W J t-stationF WT JT t =
      -(2*(1-t^6))*(W t*J t-WT t*JT t)-26*(W t*W t-WT t*WT t) := by
    unfold stationF
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hc),
    abs_of_nonneg (by norm_num : (0:ℝ)≤26)]
  have h2 := mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤26 by norm_num)
  have h3 : (2*(1-t^6))*|W t*J t-WT t*JT t| ≤ 2*(2*(1/1000000:ℝ)+(1/100000000)*144) := by
    apply mul_le_mul _ hM (abs_nonneg _) (by norm_num)
    linarith
  linarith only [h3,h2]

theorem six_station_deriv_approx_real (W J WT JT : ℝ → ℝ) {t j jt f₀ : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hJ : |J t| ≤ 144) (hJT : |JT t| ≤ 144) (hjt : |jt| ≤ 2160)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000)
    (hJDTail : |j-jt| ≤ 2/1000000)
    (hDW : HasDerivAt W (t^5*J t) t) (hDJ : HasDerivAt J j t)
    (hDWT : HasDerivAt WT (t^5*JT t) t) (hDJT : HasDerivAt JT jt t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    |deriv (stationF W J) t-deriv (stationF WT JT) t| ≤ 1/1000 := by
  rw [(stationF_deriv W J hDW hDJ hF₀).deriv,(stationF_deriv WT JT hDWT hDJT hF₀).deriv]
  have hc : 0 ≤ 1-t^6 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 6)
  have hc' : 1-t^6 ≤ 1 := by linarith [pow_nonneg ht₀ 6]
  have ht : t^5 ≤ 1 := by simpa using pow_le_pow_left₀ ht₀ ht₁ 5
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hJ hJT hJTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hN := abs_mul_sub_bound hW hjt hWTail hJDTail (by norm_num) (by norm_num) (by norm_num)
  have he : (f₀-40*t^5*W t*J t-2*(1-t^6)*(t^5*(J t)^2+W t*j))-
      (f₀-40*t^5*WT t*JT t-2*(1-t^6)*(t^5*(JT t)^2+WT t*jt)) =
      -(40*t^5)*(W t*J t-WT t*JT t)-2*(1-t^6)*
        (t^5*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 40*t^5),
    abs_of_nonneg (mul_nonneg (by norm_num) hc)]
  have h1 : 40*t^5*|W t*J t-WT t*JT t| ≤ 40*(2*(1/1000000:ℝ)+(1/100000000)*144) :=
    mul_le_mul (by linarith) hM (abs_nonneg _) (by norm_num)
  have h2 : |t^5*(J t*J t-JT t*JT t)| ≤ 144*(1/1000000:ℝ)+(1/1000000)*144 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht₀ _)]
    have h := mul_le_mul ht hS (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have h3 := (abs_add_le _ _).trans (add_le_add h2 hN)
  have h4 : 2*(1-t^6)*|t^5*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)| ≤
      2*((144*(1/1000000:ℝ)+(1/1000000)*144)+(2*(2/1000000)+(1/100000000)*2160)) :=
    mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
  linarith only [h1,h4]

#print axioms varianceNumeratorUser_deriv
#print axioms stationF_deriv
#print axioms six_station_approx_real
#print axioms six_station_deriv_approx_real
end VarianceDSix

end
end

section
namespace Stein28Even

def hornerEval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c::cs, t => (c:ℝ) + t*hornerEval cs t

def lowerStep (a b l c : ℚ) : ℚ :=
  c + (if 0 ≤ l then a*l else b*l)

def hornerLower (a b : ℚ) (cs : List ℚ) : ℚ :=
  cs.reverse.foldl (lowerStep a b) 0

theorem lower_sound (a b : ℚ) (ha : 0 ≤ a) (t : ℝ)
    (ht : t ∈ Set.Icc (a:ℝ) (b:ℝ)) (cs : List ℚ) :
    (hornerLower a b cs : ℝ) ≤ hornerEval cs t := by
  induction cs with
  | nil => simp [hornerLower,hornerEval]
  | cons c cs ih =>
    let l : ℚ := hornerLower a b cs
    let v : ℝ := hornerEval cs t
    have hL : (l:ℝ) ≤ v := ih
    have hat : 0 ≤ t := (by exact_mod_cast ha : (0:ℝ) ≤ a).trans ht.1
    have he : hornerLower a b (c::cs) = lowerStep a b l c := by
      simp [hornerLower,l]
    rw [he,hornerEval,lowerStep]
    by_cases hl : 0 ≤ l
    · rw [if_pos hl]
      push_cast
      exact add_le_add_right ((mul_le_mul_of_nonneg_right ht.1 (by exact_mod_cast hl)).trans
        (mul_le_mul_of_nonneg_left hL hat)) _
    · rw [if_neg hl]
      push_cast
      exact add_le_add_right ((mul_le_mul_of_nonpos_right ht.2 (by exact_mod_cast le_of_not_ge hl)).trans
        (mul_le_mul_of_nonneg_left hL hat)) _

def meshCert (cs : List ℚ) (lo hi margin : ℚ) : ℕ → Bool
  | 0 => decide (margin < hornerLower lo hi cs)
  | d+1 =>
    if margin < hornerLower lo hi cs then true else
      meshCert cs lo ((lo+hi)/2) margin d && meshCert cs ((lo+hi)/2) hi margin d

theorem meshCert_sound (d : ℕ) (cs : List ℚ) (a b e : ℚ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : meshCert cs a b e d = true)
    (t : ℝ) (ht : t ∈ Set.Icc (a:ℝ) (b:ℝ)) :
    (e:ℝ) < hornerEval cs t := by
  induction d generalizing a b with
  | zero =>
    have hh : e < hornerLower a b cs := of_decide_eq_true hc
    exact (show (e:ℝ) < (hornerLower a b cs : ℝ) by exact_mod_cast hh).trans_le
      (lower_sound a b ha t ht cs)
  | succ d ih =>
    by_cases hh : e < hornerLower a b cs
    · exact (show (e:ℝ) < (hornerLower a b cs : ℝ) by exact_mod_cast hh).trans_le
        (lower_sound a b ha t ht cs)
    · rw [meshCert, if_neg hh, Bool.and_eq_true] at hc
      have hL : a ≤ (a+b)/2 := by linarith
      have hR : (a+b)/2 ≤ b := by linarith
      by_cases h : t ≤ (↑((a+b)/2:ℚ):ℝ)
      · exact ih a ((a+b)/2) ha hL hc.1 ⟨ht.1,h⟩
      · exact ih ((a+b)/2) b (ha.trans hL) hR hc.2 ⟨(le_of_not_ge h),ht.2⟩

def sixF : List ℚ := [((-3267979793345022262985117715521666532243373461):ℚ)/8741892117824004271482001562878157710344323072, ((0):ℚ)/1, ((75707093110696575695961):ℚ)/33056565380087516495872, ((0):ℚ)/1, ((-2361929388358733868232125):ℚ)/1057810092162800527867904, ((0):ℚ)/1, ((317751316063307624279287629):ℚ)/29618682580558414780301312, ((-161162745964162406598876469160773526223245398125):ℚ)/4370946058912002135741000781439078855172161536, ((4351146319234459532057220675):ℚ)/135399691796838467567091712, ((0):ℚ)/1, ((-4024388757115225745521675353):ℚ)/541598767187353870268366848, ((0):ℚ)/1, ((-102052654756567105395678244641):ℚ)/34662321099990647697175478272, ((177915697960908241577044551245993454701247606675):ℚ)/4370946058912002135741000781439078855172161536, ((-65379396545954988583243532857119):ℚ)/970544990799738135520913391616, ((708578816714443918343475):ℚ)/18889465931478580854784, ((-20799047849959130241834447592887):ℚ)/8873554201597605810476922437632, ((-5432437594810736707299975):ℚ)/1057810092162800527867904, ((-56796204862431706430472252703005):ℚ)/5070602400912917605986812821504, ((247766392911150556780768425):ℚ)/8462480737302404222943232, ((-7811019792111215336526245261424858100407382035):ℚ)/312210432779428723981500055817077061083725824, ((8433268883596406701484591625):ℚ)/947797842577869272969641984, ((55745684683968770181817528276017):ℚ)/4543259751217974174964184288067584, ((-2909188428490601914078860525):ℚ)/4332790137498830962146934784, ((-7760214261849342848204271768471):ℚ)/20769187434139310514121985316880384, ((960124296648071509355408625):ℚ)/34662321099990647697175478272, ((274589747248883604613572505653):ℚ)/83076749736557242056487941267521536, ((333268236794693456260881075):ℚ)/277298568799925181577403826176, ((-396143305889532407515553008943007):ℚ)/521057374347687022178292367629895073792, ((1343701629429490483818676425):ℚ)/8873554201597605810476922437632, ((-184542462175421636205330463424433):ℚ)/297747071055821155530452781502797185024, ((4269187370704524608019436875):ℚ)/141976867225561692967630759002112, ((-12687057006529060416699037991429523):ℚ)/38111625095145107907897956032358039683072, ((8919353951862515229468215475):ℚ)/1135814937804493543741046072016896, ((-181275680285967604965629256189482913):ℚ)/1067125502664063021421142768906025111126016, ((157421885201242242748057019025):ℚ)/63605636517051638449498580032946176, ((-427843331624371995590172686418653793):ℚ)/4878288012178573812210938372141829079433216, ((130284733678712469563338613475):ℚ)/145384312038975173598853897218162688, ((-908743189345752884709074811258237561):ℚ)/19513152048714295248843753488567316317732864, ((480199376421539451983223498825):ℚ)/1329227995784915872903807060280344576, ((-2277462301381753013524325305564563363):ℚ)/89202980794122492566142873090593446023921664, ((82696035923446240409646905238375):ℚ)/521057374347687022178292367629895073792, ((-54005627544917155836725792452185909):ℚ)/4268502010656252085684571075624100444504064, ((44555148548197586426021499996975):ℚ)/595494142111642311060905563005594370048, ((-40152808016689051662561908974971963):ℚ)/5575186299632655785383929568162090376495104, ((1426119274655953053215021035719525):ℚ)/38111625095145107907897956032358039683072, ((-1312194768209514591958865155420412001):ℚ)/312210432779428723981500055817077061083725824, ((11999941602720516417722886613940625):ℚ)/609786001522321726526367296517728634929152, ((-11543002012060389):ℚ)/1851167661284900923768832, ((369047043276114268051201829631292875):ℚ)/34148016085250016685476568604992803556032512, ((-5707652868843003):ℚ)/1057810092162800527867904, ((34362401198084076237801130577221875):ℚ)/5575186299632655785383929568162090376495104, ((-58262748940588077):ℚ)/16924961474604808445886464, ((2268980283633244457102762907247734375):ℚ)/624420865558857447963000111634154122167451648, ((-234508735742282739):ℚ)/270799383593676935134183424, ((153182472778897113410495287878954375):ℚ)/34148016085250016685476568604992803556032512, ((3417557941964802681):ℚ)/30329530962491816735028543488, ((113604226223583983629793156082478125):ℚ)/39026304097428590497687506977134632635465728, ((-147293043637757337):ℚ)/8665580274997661924293869568, ((1206180523643443860973716900667006875):ℚ)/624420865558857447963000111634154122167451648, ((1057658113581550911):ℚ)/1109194275199700726309615304704, ((0):ℚ)/1, ((3286088021052907191):ℚ)/62114879411183240673338457063424, ((0):ℚ)/1, ((4734186964446996639):ℚ)/567907468902246771870523036008448, ((0):ℚ)/1, ((4603961244849923025):ℚ)/2271629875608987087482092144033792, ((0):ℚ)/1, ((3275403814814752125):ℚ)/5192296858534827628530496329220096, ((0):ℚ)/1, ((3739261224373462490445):ℚ)/16283042948365219443071636488434221056, ((0):ℚ)/1, ((3457835262850721789025):ℚ)/37218383881977644441306597687849648128, ((0):ℚ)/1, ((6027258162279096583425):ℚ)/148873535527910577765226390751398592512, ((0):ℚ)/1, ((620901870916074835039875):ℚ)/33347671958251969419410711528313284722688, ((0):ℚ)/1, ((339571445824352789475525):ℚ)/38111625095145107907897956032358039683072, ((0):ℚ)/1, ((2677114180740646584955125):ℚ)/609786001522321726526367296517728634929152, ((0):ℚ)/1, ((84172268073640931677125):ℚ)/38111625095145107907897956032358039683072, ((0):ℚ)/1, ((307516767417113408417878875):ℚ)/273184128682000133483812548839942428448260096, ((0):ℚ)/1, ((360134466173947352944569375):ℚ)/624420865558857447963000111634154122167451648, ((0):ℚ)/1, ((44865894714269669139375):ℚ)/152446500380580431631591824129432158732288, ((0):ℚ)/1, ((21609258025142003315625):ℚ)/174224571863520493293247799005065324265472, ((0):ℚ)/1, ((7112452395736086673910625):ℚ)/178405961588244985132285746181186892047843328]

def derivCoeffs (p : List ℚ) : List ℚ :=
  (p.drop 1).zipIdx |>.map fun (c,i) => c*((i:ℚ)+1)

def pAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::pAdd p q

def pScale (p : List ℚ) (c : ℚ) := p.map fun x => c*x

def pMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c::p, q => pAdd (pScale q c) (0::pMul p q)

def mono6 (n : ℕ) (x : ℚ) : List ℚ := List.replicate n 0 ++ [x]

def coeff6 : ℕ → ℚ
  | 0 => 1
  | j+1 => coeff6 j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-5)/((12+4*(j:ℚ))*((j:ℚ)+1)))

def wTerm6 (j : ℕ) : List ℚ :=
  let q := coeff6 j * (72/(6+2*(j:ℚ)))
  let k := 7-2*(j:ℚ)
  pAdd (mono6 0 (q/13))
    (pAdd (mono6 (6+2*j) (-q/k)) (mono6 13 (q/k-q/13)))

def wTrunc6 : List ℚ := (List.range 21).foldl (fun acc j => pAdd acc (wTerm6 j)) [0]

def nTrunc6 : List ℚ :=
  let u := pAdd [1] (mono6 6 (-1))
  let v := pAdd [1] (mono6 8 (-1))
  pAdd (pScale (pMul v (pMul u (pMul u u))) (3/2)) (pScale (pMul wTrunc6 wTrunc6) (-1))

def fTrunc6 : List ℚ :=
  let u := pAdd [1] (mono6 6 (-1))
  pAdd (pMul u ((derivCoeffs nTrunc6).drop 5)) (pScale nTrunc6 26)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem six_polynomial_arithmetic :
    fTrunc6.take 93 = sixF ∧ (fTrunc6.drop 93).all (fun c => c == 0) = true ∧
      ((derivCoeffs nTrunc6).take 5).all (fun c => c == 0) = true := by
  decide +kernel

#print axioms six_polynomial_arithmetic

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem six_horner_certificate :
    meshCert (sixF.map (fun c => -c)) 0 (43/100) (1/100) 4 = true ∧
    meshCert (derivCoeffs sixF) (43/100) (47/100) 1 1 = true ∧
    meshCert sixF (47/100) (3/4) (1/100) 5 = true := by
  decide +kernel

theorem hornerEval_neg (cs : List ℚ) (t : ℝ) :
    hornerEval (cs.map (fun c => -c)) t = -hornerEval cs t := by
  induction cs with
  | nil => simp [hornerEval]
  | cons c cs ih =>
    simp only [List.map_cons, hornerEval, ih, Rat.cast_neg]
    ring

/-- The paper's three numerical inequalities transfer with the actual error
bounds. No assumption is made here that a concrete geometric F has these errors. -/
theorem six_unique_stationarity_window (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (43/100) (47/100)))
    (hF : ∀ t ∈ Set.Icc 0 (3/4), |F t - hornerEval sixF t| ≤ 1/1000)
    (hF' : ∀ t ∈ Set.Ioo (43/100) (47/100),
      |deriv F t - hornerEval (derivCoeffs sixF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (3/4)) (hy : y ∈ Set.Icc 0 (3/4))
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have hL (t : ℝ) (ht : t ∈ Set.Icc 0 (43/100)) : F t < 0 := by
    have hh := meshCert_sound 4 _ 0 (43/100) (1/100) (by norm_num) (by norm_num)
      six_horner_certificate.1 t (by simpa using ht)
    rw [hornerEval_neg] at hh
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨ht.1,ht.2.trans (by norm_num)⟩)).2
    linarith
  have hR (t : ℝ) (ht : t ∈ Set.Icc (47/100) (3/4)) : 0 < F t := by
    have hh := meshCert_sound 5 _ (47/100) (3/4) (1/100) (by norm_num) (by norm_num)
      six_horner_certificate.2.2 t (by simpa using ht)
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨(by norm_num : (0:ℝ) ≤ 47/100).trans ht.1,ht.2⟩)).1
    linarith
  have hM : StrictMonoOn F (Set.Icc (43/100) (47/100)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hh := meshCert_sound 1 _ (43/100) (47/100) 1 (by norm_num) (by norm_num)
      six_horner_certificate.2.1 t (by simpa using (Set.Ioo_subset_Icc_self ht))
    push_cast at hh
    have h := (abs_le.mp (hF' t ht)).1
    linarith
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 (3/4)) (hFt : F t = 0) :
      t ∈ Set.Icc (43/100) (47/100) := by
    constructor
    · by_contra hh
      linarith [hL t ⟨ht.1,(lt_of_not_ge hh).le⟩]
    · by_contra hh
      linarith [hR t ⟨(lt_of_not_ge hh).le,ht.2⟩]
  exact hM.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

noncomputable def sixCutNum : ℝ :=
  (1-(4096/(945*Real.pi))^2/2)*(3/2)*(1-(3/4)^8)

noncomputable def sixCutDen : ℝ := (1-(3/4)^6)^4

theorem six_cutoff_numeric :
    (3/2:ℝ)-(131072/(35035*Real.pi))^2 < 819/10000 ∧
    (845/10000:ℝ)^3*sixCutDen < sixCutNum^3 := by
  have hp0 : (314159/100000:ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    linarith
  have hp1 : Real.pi < (314160/100000:ℝ) := by
    have h := Real.pi_lt_d6
    linarith
  have hn1 : (0:ℝ) ≤ 131072 / (35035 * (314160/100000)) := by norm_num
  have hm : (131072:ℝ)/(35035*(314160/100000)) ≤ 131072/(35035*Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hp1.le (by norm_num))
  have hm2 := pow_le_pow_left₀ hn1 hm 2
  have hb : (3/2:ℝ)-(131072/(35035*(314160/100000)))^2 < 819/10000 := by norm_num
  refine ⟨by linarith, ?_⟩
  let B : ℝ := (1-(4096/(945*(314159/100000)))^2/2)*(3/2)*(1-(3/4)^8)
  have hB : 0 ≤ B := by norm_num [B]
  have hs : (4096:ℝ)/(945*Real.pi) ≤ 4096/(945*(314159/100000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hp0.le (by norm_num))
  have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ (4096:ℝ)/(945*Real.pi)) hs 2
  have hBN : B ≤ sixCutNum := by
    unfold B sixCutNum
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by norm_num)) (by norm_num)
  have hrat : (845/10000:ℝ)^3*sixCutDen < B^3 := by norm_num [sixCutDen,B]
  exact hrat.trans_le (pow_le_pow_left₀ hB hBN 3)

/-- End-to-end numerical implications for dimension six, conditional on the
geometric cutoff, approximation and stationary-point hypotheses stated below. -/
theorem six_candidate_unique (V F : ℝ → ℝ)
    (hball : V 0 ≤ (3/2:ℝ)-(131072/(35035*Real.pi))^2)
    (hcut : ∀ t ∈ Set.Ico (3/4) 1, sixCutNum^3 ≤ (V t)^3*sixCutDen)
    (hV : ∀ t ∈ Set.Ico 0 1, 0 ≤ V t)
    (hstation : ∀ t ∈ Set.Ioo 0 (3/4), (∀ s ∈ Set.Ico 0 1, V t ≤ V s) → F t = 0)
    (hcont : ContinuousOn F (Set.Icc (43/100) (47/100)))
    (hF : ∀ t ∈ Set.Icc 0 (3/4), |F t - hornerEval sixF t| ≤ 1/1000)
    (hF' : ∀ t ∈ Set.Ioo (43/100) (47/100),
      |deriv F t - hornerEval (derivCoeffs sixF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (hxmin : ∀ s ∈ Set.Ico 0 1, V x ≤ V s) (hymin : ∀ s ∈ Set.Ico 0 1, V y ≤ V s) :
    x = y := by
  have restrict (t : ℝ) (ht : t ∈ Set.Ioo 0 1)
      (hm : ∀ s ∈ Set.Ico 0 1, V t ≤ V s) : t ∈ Set.Ioo 0 (3/4) := by
    refine ⟨ht.1, ?_⟩
    by_contra h
    have hc := hcut t ⟨le_of_not_gt h, ht.2⟩
    have hh : V t ≤ 819/10000 :=
      ((hm 0 (by norm_num)).trans hball).trans six_cutoff_numeric.1.le
    have hp := pow_le_pow_left₀ (hV t ⟨ht.1.le,ht.2⟩)
      (hh.trans (by norm_num : (819/10000:ℝ) ≤ 845/10000)) 3
    have htlt := (hc.trans (mul_le_mul_of_nonneg_right hp
      (by norm_num [sixCutDen] : 0 ≤ sixCutDen))).trans_lt six_cutoff_numeric.2
    exact (lt_irrefl _) htlt
  have hx' := restrict x hx hxmin
  have hy' := restrict y hy hymin
  exact six_unique_stationarity_window F hcont hF hF' (Set.Ioo_subset_Icc_self hx')
    (Set.Ioo_subset_Icc_self hy') (hstation x hx' hxmin) (hstation y hy' hymin)

#print axioms six_candidate_unique

#print axioms six_unique_stationarity_window

#print axioms six_horner_certificate

#print axioms meshCert_sound
end Stein28Even
end

section

open Set
open scoped BigOperators
noncomputable section
namespace Stein28Even

theorem hornerEval_pAdd (p q : List ℚ) (t : ℝ) :
    hornerEval (pAdd p q) t = hornerEval p t + hornerEval q t := by
  induction p generalizing q with
  | nil => simp [hornerEval,pAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [hornerEval,pAdd]
    | cons b q => simp only [pAdd,hornerEval,ih,Rat.cast_add]; ring

theorem hornerEval_pScale (p : List ℚ) (c : ℚ) (t : ℝ) :
    hornerEval (pScale p c) t = (c:ℝ)*hornerEval p t := by
  induction p with
  | nil => simp [pScale,hornerEval]
  | cons a p ih =>
    change (↑(c*a):ℝ)+t*hornerEval (pScale p c) t = _
    rw [Rat.cast_mul,ih,hornerEval]
    ring

theorem hornerEval_pMul (p q : List ℚ) (t : ℝ) :
    hornerEval (pMul p q) t = hornerEval p t * hornerEval q t := by
  induction p with
  | nil => simp [pMul,hornerEval]
  | cons a p ih =>
    rw [pMul,hornerEval_pAdd,hornerEval_pScale,hornerEval,ih,hornerEval]
    simp only [Rat.cast_zero,zero_add]
    ring

theorem hornerEval_append (p q : List ℚ) (t : ℝ) :
    hornerEval (p++q) t = hornerEval p t+t^p.length*hornerEval q t := by
  induction p with
  | nil => simp [hornerEval]
  | cons a p ih => simp only [List.cons_append,hornerEval,ih,List.length_cons,pow_succ]; ring

theorem hornerEval_zero_list {p : List ℚ}
    (h : p.all (fun c => c==0)=true) (t : ℝ) : hornerEval p t=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [hornerEval,h.1,ih h.2]
    simp

theorem hornerEval_mono6 (n : ℕ) (x : ℚ) (t : ℝ) :
    hornerEval (mono6 n x) t = (x:ℝ)*t^n := by
  unfold mono6
  rw [hornerEval_append,hornerEval_zero_list (by simp),List.length_replicate]
  simp [hornerEval,mul_comm]

def indexedScale (p : List ℚ) (k : ℕ) : List ℚ :=
  (p.zipIdx k).map fun (c,i) => c*(i:ℚ)

theorem indexedScale_cons (a : ℚ) (p : List ℚ) (k : ℕ) :
    indexedScale (a::p) k = (a*(k:ℚ))::indexedScale p (k+1) := by
  simp [indexedScale,List.zipIdx_cons]

theorem indexedScale_succ (p : List ℚ) (k : ℕ) :
    indexedScale p (k+1)=pAdd p (indexedScale p k) := by
  induction p generalizing k with
  | nil => rfl
  | cons a p ih =>
    rw [indexedScale_cons,indexedScale_cons,pAdd,ih]
    congr 1
    push_cast
    ring

theorem derivCoeffs_cons (a : ℚ) (p : List ℚ) : derivCoeffs (a::p)=indexedScale p 1 := by
  unfold derivCoeffs indexedScale
  rw [List.drop_succ_cons,List.drop_zero]
  induction p with
  | nil => rfl
  | cons a p ih =>
    -- the shifted index identity can be proved by a local induction starting at arbitrary offsets.
    have H (p : List ℚ) (k : ℕ) :
        ((p.zipIdx k).map fun (c,i) => c*((i:ℚ)+1)) =
          ((p.zipIdx (k+1)).map fun (c,i) => c*(i:ℚ)) := by
      induction p generalizing k with
      | nil => rfl
      | cons b p ih =>
        simp only [List.zipIdx_cons,List.map_cons,ih,Nat.cast_add,Nat.cast_one]
    exact H _ _

theorem hornerEval_deriv (p : List ℚ) (t : ℝ) :
    HasDerivAt (hornerEval p) (hornerEval (derivCoeffs p) t) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have h := (hasDerivAt_const t (a:ℝ)).add ((hasDerivAt_id t).mul ih)
    convert h using 1 <;> try rfl
    cases p with
    | nil => simp [derivCoeffs,hornerEval]
    | cons b p =>
      rw [derivCoeffs_cons,derivCoeffs_cons,indexedScale_cons,indexedScale_succ,hornerEval,
        hornerEval_pAdd,hornerEval]
      push_cast
      simp only [id_eq]
      ring

theorem hornerEval_fTrunc_sixF (t : ℝ) : hornerEval fTrunc6 t=hornerEval sixF t := by
  rw [← List.take_append_drop 93 fTrunc6,hornerEval_append,six_polynomial_arithmetic.1,
    hornerEval_zero_list six_polynomial_arithmetic.2.1]
  ring

theorem hornerEval_nTrunc_deriv_drop (t : ℝ) :
    hornerEval (derivCoeffs nTrunc6) t = t^5*hornerEval ((derivCoeffs nTrunc6).drop 5) t := by
  calc
    _ = hornerEval ((derivCoeffs nTrunc6).take 5 ++ (derivCoeffs nTrunc6).drop 5) t := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [hornerEval_append,hornerEval_zero_list six_polynomial_arithmetic.2.2,zero_add]
      have h : 5 ≤ (derivCoeffs nTrunc6).length := by decide +kernel
      rw [List.length_take,min_eq_left h]

theorem hornerEval_wTerm6 (j : ℕ) (t : ℝ) :
    hornerEval (wTerm6 j) t =
      (coeff6 j : ℝ)*(72/(6+2*(j:ℝ)))*
        ((1-t^13)/13-(t^(6+2*j)-t^13)/(7-2*(j:ℝ))) := by
  simp only [wTerm6,hornerEval_pAdd,hornerEval_mono6,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,pow_zero,mul_one]
  ring

theorem hornerEval_wTrunc6 (t : ℝ) :
    hornerEval wTrunc6 t =
      ∑ j ∈ Finset.range 21, (coeff6 j : ℝ)*(72/(6+2*(j:ℝ)))*
        ((1-t^13)/13-(t^(6+2*j)-t^13)/(7-2*(j:ℝ))) := by
  have h (n : ℕ) : hornerEval ((List.range n).foldl (fun acc j => pAdd acc (wTerm6 j)) [0]) t =
      ∑ j ∈ Finset.range n, hornerEval (wTerm6 j) t := by
    induction n with
    | zero => simp [hornerEval]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hornerEval_pAdd,ih,
        Finset.sum_range_succ]
  rw [wTrunc6,h]
  exact Finset.sum_congr rfl fun j _ => hornerEval_wTerm6 j t

theorem hornerEval_nTrunc6 (t : ℝ) :
    hornerEval nTrunc6 t = (3/2)*(1-t^8)*(1-t^6)^3-(hornerEval wTrunc6 t)^2 := by
  simp only [nTrunc6,hornerEval_pAdd,hornerEval_pScale,hornerEval_pMul,hornerEval_mono6,
    hornerEval,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,mul_zero,add_zero]
  ring

theorem hornerEval_sixF_of_numerator_deriv {t a : ℝ} (ht : t ≠ 0)
    (hN : HasDerivAt (hornerEval nTrunc6) (t^5*a) t) :
    hornerEval sixF t = (1-t^6)*a+26*hornerEval nTrunc6 t := by
  have hD := (hornerEval_deriv nTrunc6 t).deriv.symm.trans hN.deriv
  rw [hornerEval_nTrunc_deriv_drop] at hD
  have hcoeff := mul_left_cancel₀ (pow_ne_zero 5 ht) hD
  rw [← hornerEval_fTrunc_sixF,fTrunc6,hornerEval_pAdd,hornerEval_pMul,hornerEval_pScale,hcoeff]
  simp only [hornerEval_pAdd,hornerEval,hornerEval_mono6,Rat.cast_one,add_zero,mul_zero,
    Rat.cast_neg,Rat.cast_ofNat]
  ring

#print axioms hornerEval_wTrunc6
#print axioms hornerEval_sixF_of_numerator_deriv
#print axioms hornerEval_deriv
#print axioms hornerEval_fTrunc_sixF
#print axioms hornerEval_nTrunc_deriv_drop
end Stein28Even
end
end

section

open Set
noncomputable section
namespace VarianceDSix
open Stein28Even

theorem coeff6_eq_angular (j : ℕ) : coeff6 j = angularCoeffSix j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [coeff6,angularCoeffSix,ih]

theorem horner_w_eq_trunc (t : ℝ) : hornerEval wTrunc6 t = truncW t := by
  rw [hornerEval_wTrunc6]
  simp only [coeff6_eq_angular,truncW,sixC,radialWTerm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horner_station_eq_nonzero {t : ℝ} (ht : t ≠ 0) :
    hornerEval sixF t = stationF truncW truncJ t := by
  have hN : hornerEval nTrunc6 = varianceNumeratorUser truncW := by
    funext x
    rw [hornerEval_nTrunc6,horner_w_eq_trunc,varianceNumeratorUser]
  have hder := varianceNumeratorUser_deriv truncW truncJ (truncW_deriv t)
  rw [← hN] at hder
  rw [hornerEval_sixF_of_numerator_deriv ht hder,hN]
  unfold varianceNumeratorUser stationF stationBase
  ring

theorem differentiable_station_base : Differentiable ℝ stationBase := by
  unfold stationBase
  fun_prop

theorem horner_station_eq : hornerEval sixF = stationF truncW truncJ := by
  have h₁ : Continuous (hornerEval sixF) :=
    continuous_iff_continuousAt.mpr fun t => (hornerEval_deriv sixF t).continuousAt
  have h₂ : Continuous (stationF truncW truncJ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stationF_deriv truncW truncJ (truncW_deriv t) (truncJ_deriv t)
        (differentiable_station_base t).hasDerivAt).continuousAt
  have he : EqOn (hornerEval sixF) (stationF truncW truncJ) ({0}ᶜ : Set ℝ) :=
    fun _ h => horner_station_eq_nonzero (by simpa using h)
  have h := he.closure h₁ h₂
  rw [closure_compl_singleton] at h
  exact funext fun t => h (mem_univ t)

theorem six_series_horner_approx {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/4)) :
    |stationF seriesW seriesJ t-hornerEval sixF t|≤1/1000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact six_station_approx_real _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

theorem six_series_horner_deriv_approx {t : ℝ} (ht : t ∈ Ioo (43/100:ℝ) (47/100)) :
    |deriv (stationF seriesW seriesJ) t-hornerEval (derivCoeffs sixF) t|≤1/1000 := by
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hW,_,hJ,hJT,hjt,hWTail,hJTail,hJDTail⟩ :=
    series_trunc_envelopes hto.1.le hto.2.le
  rw [← (hornerEval_deriv sixF t).deriv,horner_station_eq]
  exact six_station_deriv_approx_real _ _ _ _ hto.1.le hto.2.le hW hJ hJT hjt hWTail
    hJTail hJDTail (seriesW_deriv hto) (seriesJ_deriv hto) (truncW_deriv t)
    (truncJ_deriv t) (differentiable_station_base t).hasDerivAt

theorem six_series_continuous_station :
    ContinuousOn (stationF seriesW seriesJ) (Icc (43/100:ℝ) (47/100)) := by
  intro t ht
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (stationF_deriv seriesW seriesJ (seriesW_deriv hto) (seriesJ_deriv hto)
    (differentiable_station_base t).hasDerivAt).continuousAt.continuousWithinAt

#print axioms six_series_horner_approx
#print axioms six_series_horner_deriv_approx
#print axioms six_series_continuous_station
end VarianceDSix
end
end

section

open Set
noncomputable section
namespace VarianceDSix
open Stein28Even
set_option maxHeartbeats 1200000

theorem six_station_approx_real_sharp (W J WT JT : ℝ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hWT : |WT t| ≤ 2) (hJT : |JT t| ≤ 144)
    (hWTail : |W t-WT t| ≤ 1/100000000)
    (hJTail : |J t-JT t| ≤ 1/1000000) :
    |stationF W J t-stationF WT JT t| ≤ 1/100000 := by
  have hc : 0 ≤ 1-t^6 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 6)
  have hc' : 1-t^6 ≤ 1 := by linarith [pow_nonneg ht₀ 6]
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hW hWT hWTail hWTail (by norm_num) (by norm_num) (by norm_num)
  have he : stationF W J t-stationF WT JT t =
      -(2*(1-t^6))*(W t*J t-WT t*JT t)-26*(W t*W t-WT t*WT t) := by
    unfold stationF
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hc),
    abs_of_nonneg (by norm_num : (0:ℝ)≤26)]
  have h2 := mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤26 by norm_num)
  have h3 : (2*(1-t^6))*|W t*J t-WT t*JT t| ≤ 2*(2*(1/1000000:ℝ)+(1/100000000)*144) := by
    apply mul_le_mul _ hM (abs_nonneg _) (by norm_num)
    linarith
  linarith only [h3,h2]


theorem six_series_horner_approx_sharp {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/4)) :
    |stationF seriesW seriesJ t-hornerEval sixF t|≤1/100000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact six_station_approx_real_sharp _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

def hornerRat (p : List ℚ) (q : ℚ) := p.foldr (fun c a => c+q*a) 0

theorem hornerRat_cast (p : List ℚ) (q : ℚ) : (hornerRat p q : ℝ) = hornerEval p (q:ℝ) := by
  induction p with
  | nil => simp [hornerRat,hornerEval]
  | cons a p ih =>
    change ((a+q*hornerRat p q:ℚ):ℝ) = (a:ℝ)+(q:ℝ)*hornerEval p (q:ℝ)
    rw [Rat.cast_add,Rat.cast_mul,ih]

theorem six_ratio_bracket_rational :
    hornerRat sixF (44872/100000) < -(1/100000:ℚ) ∧
    (1/100000:ℚ) < hornerRat sixF (44874/100000) := by decide +kernel

theorem six_ratio_bracket_sign :
    stationF seriesW seriesJ (44872/100000) < 0 ∧
      0 < stationF seriesW seriesJ (44874/100000) := by
  have h := six_ratio_bracket_rational
  have hL := (Rat.cast_lt (K:=ℝ)).2 h.1
  have hR := (Rat.cast_lt (K:=ℝ)).2 h.2
  rw [hornerRat_cast] at hL hR
  push_cast at hL hR
  have hAbsL := abs_le.mp (six_series_horner_approx_sharp (t:=44872/100000) (by norm_num))
  have hAbsR := abs_le.mp (six_series_horner_approx_sharp (t:=44874/100000) (by norm_num))
  exact ⟨by linarith only [hL,hAbsL.2],by linarith only [hR,hAbsR.1]⟩

theorem six_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (3/4) ∧ stationF seriesW seriesJ t = 0 := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (44872/100000:ℝ) (44874/100000)) :=
    six_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (44872/100000:ℝ) ≤ 44874/100000) hc
    six_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (3/4) :=
    ⟨(by norm_num : (0:ℝ) ≤ 44872/100000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  refine ⟨t,⟨htr,he⟩,?_⟩
  intro y hy
  exact six_unique_stationarity_window _ six_series_continuous_station
    (fun _ hx => six_series_horner_approx hx) (fun _ hx => six_series_horner_deriv_approx hx)
    hy.1 htr hy.2 he

def optimalRatioSix : ℝ := Classical.choose six_station_root

theorem optimalRatioSix_spec :
    optimalRatioSix ∈ Icc (0:ℝ) (3/4) ∧ stationF seriesW seriesJ optimalRatioSix = 0 :=
  (Classical.choose_spec six_station_root).1

theorem optimalRatioSix_bracket : optimalRatioSix ∈ Ioo (44872/100000:ℝ) (44874/100000) := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (44872/100000:ℝ) (44874/100000)) :=
    six_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (44872/100000:ℝ) ≤ 44874/100000) hc
    six_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (3/4) :=
    ⟨(by norm_num : (0:ℝ) ≤ 44872/100000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  unfold optimalRatioSix
  rw [← (Classical.choose_spec six_station_root).2 t ⟨htr,he⟩]
  exact ht

#print axioms six_station_root
#print axioms optimalRatioSix_bracket
end VarianceDSix
end
end
