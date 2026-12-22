/- SPDX-License-Identifier: MIT -/
import Mathlib
set_option warningAsError true
noncomputable section
namespace ShellVarianceThird

def meanFirst (j1 : ℝ) : ℝ := -j1-1/8
def meanSecond (j1 j2 : ℝ) : ℝ := 3*j2/4-j1^2/4+j1/8-15/128
def meanThird (j1 j2 j3 : ℝ) : ℝ :=
    -7*j3/24+j1*j2/8+5*j2/32-7*j1^2/32+15*j1/128-75/1024

def varianceSecondCoeff (j1 j2 : ℝ) : ℝ := j2-j1^2-j1+7/16
def varianceThirdCoeff (j1 j2 j3 : ℝ) : ℝ :=
    -j1^3+5*j1^2/4+5*j1*j2/2-7*j1/8-j2/4-3*j3/2+15/64

def unscaledThirdCoeff (j1 j2 j3 L : ℝ) : ℝ :=
    varianceThirdCoeff j1 j2 j3+2*L*varianceSecondCoeff j1 j2+L^2

/-- Exact coefficient calculation for the normalized actual moment
polynomials. This does not by itself validate a moment expansion. -/
theorem variance_coefficient_identity (j1 j2 j3 : ℝ) :
    2*(-2*j1-2*meanFirst j1)=1/2 ∧
    2*(2*j2-2*meanSecond j1 j2-(meanFirst j1)^2)=varianceSecondCoeff j1 j2 ∧
    2*(-4*j3/3-2*meanThird j1 j2 j3-2*meanFirst j1*meanSecond j1 j2)=
      varianceThirdCoeff j1 j2 j3 := by
  unfold meanFirst meanSecond meanThird varianceSecondCoeff varianceThirdCoeff
  constructor
  · ring
  constructor <;> ring

private theorem pow_le_earlier {t : ℝ} (ht : 0≤t) (ht1 : t≤1) {a b : ℕ} (hab : a≤b) :
    t^b≤t^a := pow_le_pow_of_le_one ht ht1 hab

private theorem abs_prod_bound {x y K L : ℝ} (hx : |x|≤K) (hy : |y|≤L) (hK : 0≤K) :
    |x*y|≤K*L := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hK

/-- Uniform fourth-order error transfer from normalized first and second
moment cubic Taylor polynomials. The input error bounds are explicit. -/
theorem normalized_variance_third_remainder {t a b c A B C M S K : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hK : 1≤K)
    (ha : |a|≤K) (hb : |b|≤K) (hc : |c|≤K) (hM : |M|≤K)
    (hm : |M-(1+a*t+b*t^2+c*t^3)|≤K*t^4)
    (hs : |S-(1+A*t+B*t^2+C*t^3)|≤K*t^4) :
    |(2*S-2*M^2) -
      (2*(A-2*a)*t+2*(B-2*b-a^2)*t^2+2*(C-2*c-2*a*b)*t^3)|≤
      24*K^2*t^4 := by
  let P := 1+a*t+b*t^2+c*t^3
  let Q := 1+A*t+B*t^2+C*t^3
  let W := 1+2*a*t+(2*b+a^2)*t^2+(2*c+2*a*b)*t^3
  have hK0 : 0≤K := by linarith
  have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have ht3 : t^3≤1 := by
    have h := pow_le_pow_left₀ ht ht1 3
    simpa using h
  have ht5 : t^5≤t^4 := pow_le_earlier ht ht1 (by decide)
  have ht6 : t^6≤t^4 := pow_le_earlier ht ht1 (by decide)
  have hP : |P|≤4*K := by
    have h1 : |a*t|≤K := by rw [abs_mul,abs_of_nonneg ht]; nlinarith [mul_le_mul ha ht1 ht hK0]
    have h2 : |b*t^2|≤K := by rw [abs_mul,abs_of_nonneg (sq_nonneg t)]; nlinarith [mul_le_mul hb ht2 (sq_nonneg t) hK0]
    have h3 : |c*t^3|≤K := by rw [abs_mul,abs_of_nonneg (pow_nonneg ht 3)]; nlinarith [mul_le_mul hc ht3 (pow_nonneg ht 3) hK0]
    unfold P
    calc
      _ ≤ |(1:ℝ)+a*t+b*t^2|+|c*t^3| := abs_add_le _ _
      _ ≤ |(1:ℝ)+a*t|+|b*t^2|+|c*t^3| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |(1:ℝ)|+|a*t|+|b*t^2|+|c*t^3| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ _ := by rw [abs_one]; linarith
  have hMP : |M+P|≤5*K := (abs_add_le _ _).trans (by linarith)
  have hM2 : |M^2-P^2|≤5*K^2*t^4 := by
    rw [show M^2-P^2=(M-P)*(M+P) by ring,abs_mul]
    apply le_trans (mul_le_mul (show |M-P|≤K*t^4 from hm) hMP (abs_nonneg _) (by positivity))
    ring_nf
    rfl
  have hab : |a*c|≤K^2 := by simpa only [pow_two] using abs_prod_bound ha hc hK0
  have hbc : |b*c|≤K^2 := by simpa only [pow_two] using abs_prod_bound hb hc hK0
  have hb2 : b^2≤K^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
    rwa [sq_abs] at h
  have hc2 : c^2≤K^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rwa [sq_abs] at h
  have hp1 : |(b^2+2*a*c)*t^4|≤3*K^2*t^4 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht 4)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht 4)
    have h := abs_add_le (b^2) (2*a*c)
    rw [abs_of_nonneg (sq_nonneg b),show 2*a*c=2*(a*c) by ring,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h
    rw [show 2*a*c=2*(a*c) by ring]
    linarith
  have hp2 : |2*b*c*t^5|≤2*K^2*t^4 := by
    rw [show 2*b*c*t^5=2*(b*c)*t^5 by ring,abs_mul,abs_mul,abs_of_nonneg (by norm_num :0≤(2:ℝ)),abs_of_nonneg (pow_nonneg ht 5)]
    have h := mul_le_mul hbc ht5 (pow_nonneg ht 5) (sq_nonneg K)
    nlinarith
  have hp3 : |c^2*t^6|≤K^2*t^4 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul hc2 ht6 (pow_nonneg ht 6) (sq_nonneg K)
  have hpoly : |P^2-W|≤6*K^2*t^4 := by
    rw [show P^2-W=(b^2+2*a*c)*t^4+2*b*c*t^5+c^2*t^6 by dsimp [P,W]; ring]
    calc
      _ ≤ |(b^2+2*a*c)*t^4+2*b*c*t^5|+|c^2*t^6| := abs_add_le _ _
      _ ≤ |(b^2+2*a*c)*t^4|+|2*b*c*t^5|+|c^2*t^6| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hM3 : |M^2-W|≤11*K^2*t^4 := by
    rw [show M^2-W=(M^2-P^2)+(P^2-W) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have he : (2*S-2*M^2) -
      (2*(A-2*a)*t+2*(B-2*b-a^2)*t^2+2*(C-2*c-2*a*b)*t^3) =
      2*(S-Q)-2*(M^2-W) := by dsimp [Q,W]; ring
  rw [he]
  calc
    _ ≤ |2*(S-Q)|+|2*(M^2-W)| := abs_sub _ _
    _ ≤ _ := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      have hs' : |S-Q|≤K*t^4 := hs
      have hk : K≤K^2 := by nlinarith
      have hk' := mul_le_mul_of_nonneg_right hk (pow_nonneg ht 4)
      linarith

#print axioms variance_coefficient_identity
#print axioms normalized_variance_third_remainder
end ShellVarianceThird

namespace ShellVarianceThird

/-- Fourth-order outer-scale transfer. R is the squared outer radius,
V the normalized variance. This assumes their indicated uniform errors. -/
theorem unscaled_variance_third_remainder {t L c b R V K : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hK : 1≤K)
    (hL : |L|≤K) (hc : |c|≤K) (hb : |b|≤K) (hR : |R|≤K)
    (hE : |R-(1+2*L*t+2*L^2*t^2)|≤K*t^3)
    (hV : |V-(t/2+c*t^2+b*t^3)|≤K*t^4) :
    |R*V-(t/2+(c+L)*t^2+(b+2*L*c+L^2)*t^3)|≤10*K^3*t^4 := by
  let T := t/2+c*t^2+b*t^3
  let E := 1+2*L*t+2*L^2*t^2
  have hK0 : 0≤K := by linarith
  have ht2 : t^2≤t := by simpa only [pow_one] using pow_le_earlier ht ht1 (a:=1) (b:=2) (by decide)
  have ht3 : t^3≤t := by simpa only [pow_one] using pow_le_earlier ht ht1 (a:=1) (b:=3) (by decide)
  have ht5 : t^5≤t^4 := pow_le_earlier ht ht1 (by decide)
  have hT : |T|≤3*K*t := by
    unfold T
    calc
      _ ≤ |t/2+c*t^2|+|b*t^3| := abs_add_le _ _
      _ ≤ |t/2|+|c*t^2|+|b*t^3| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 3*K*t := by
        rw [abs_of_nonneg (by positivity : 0≤t/2),abs_mul,abs_mul,
          abs_of_nonneg (sq_nonneg t),abs_of_nonneg (pow_nonneg ht 3)]
        have h1 := mul_le_mul hc ht2 (sq_nonneg t) hK0
        have h2 := mul_le_mul hb ht3 (pow_nonneg ht 3) hK0
        nlinarith [mul_le_mul_of_nonneg_right hK ht]
  have h1 : |R*(V-T)|≤K^2*t^4 := by
    rw [abs_mul]
    have h := mul_le_mul hR (show |V-T|≤K*t^4 from hV) (abs_nonneg _) hK0
    nlinarith only [h]
  have h2 : |(R-E)*T|≤3*K^2*t^4 := by
    rw [abs_mul]
    have h := mul_le_mul (show |R-E|≤K*t^3 from hE) hT (abs_nonneg _) (by positivity)
    nlinarith only [h]
  have hLb : |L*b|≤K^2 := by simpa only [pow_two] using abs_prod_bound hL hb hK0
  have hL2 : L^2≤K^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg L) hL 2
    rwa [sq_abs] at h
  have h3 : |2*L*b*t^4|≤2*K^2*t^4 := by
    rw [show 2*L*b*t^4=2*(L*b)*t^4 by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (pow_nonneg ht 4)]
    nlinarith [mul_le_mul_of_nonneg_right hLb (pow_nonneg ht 4)]
  have h4 : |2*L^2*c*t^4|≤2*K^3*t^4 := by
    rw [show 2*L^2*c*t^4=2*(L^2*c)*t^4 by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (pow_nonneg ht 4),abs_mul,abs_of_nonneg (sq_nonneg L)]
    have h := mul_le_mul hL2 hc (abs_nonneg _) (sq_nonneg K)
    nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg ht 4)]
  have h5 : |2*L^2*b*t^5|≤2*K^3*t^4 := by
    rw [show 2*L^2*b*t^5=2*(L^2*b)*t^5 by ring,abs_mul,abs_mul,
      abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg (pow_nonneg ht 5),abs_mul,abs_of_nonneg (sq_nonneg L)]
    have h := mul_le_mul hL2 hb (abs_nonneg _) (sq_nonneg K)
    nlinarith [mul_le_mul h ht5 (pow_nonneg ht 5) (show 0≤K^2*K by positivity)]
  have hid : R*V-(t/2+(c+L)*t^2+(b+2*L*c+L^2)*t^3) =
      R*(V-T)+(R-E)*T+2*L*b*t^4+2*L^2*c*t^4+2*L^2*b*t^5 := by
    dsimp [T,E]
    ring
  rw [hid]
  calc
    _ ≤ |R*(V-T)+(R-E)*T+2*L*b*t^4+2*L^2*c*t^4|+|2*L^2*b*t^5| := abs_add_le _ _
    _ ≤ |R*(V-T)+(R-E)*T+2*L*b*t^4|+|2*L^2*c*t^4|+|2*L^2*b*t^5| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |R*(V-T)+(R-E)*T|+|2*L*b*t^4|+|2*L^2*c*t^4|+|2*L^2*b*t^5| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ |R*(V-T)|+|(R-E)*T|+|2*L*b*t^4|+|2*L^2*c*t^4|+|2*L^2*b*t^5| :=
      add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ _ := by
      have hK2 : K^2≤K^3 := by nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
      have hK4 := mul_le_mul_of_nonneg_right hK2 (pow_nonneg ht 4)
      linarith

#print axioms unscaled_variance_third_remainder
end ShellVarianceThird
