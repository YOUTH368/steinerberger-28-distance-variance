/- SPDX-License-Identifier: MIT -/
import ShellFourthCoefficientAlgebra
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace ShellVarianceFourth

private theorem abs_term_const {t K a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : 0 ≤ K) (ha : |a| ≤ K) (i : ℕ) : |a*t^i| ≤ K := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht i)]
  have hi : t^i ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 i
  simpa using mul_le_mul ha hi (pow_nonneg ht i) hK

private theorem abs_term_linear {t K a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : 0 ≤ K) (ha : |a| ≤ K) (i : ℕ) (hi : 1 ≤ i) : |a*t^i| ≤ K*t := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht i)]
  have hti : t^i ≤ t := by simpa only [pow_one] using pow_le_pow_of_le_one ht ht1 hi
  exact mul_le_mul ha hti (pow_nonneg ht i) hK

private theorem abs_prod_term {t K a b : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : 0 ≤ K) (ha : |a| ≤ K) (hb : |b| ≤ K) (i : ℕ) (hi : 5 ≤ i) :
    |a*b*t^i| ≤ K^2*t^5 := by
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ht i)]
  have ht_i := pow_le_pow_of_le_one ht ht1 hi
  have hab : |a| * |b| ≤ K^2 := by
    rw [pow_two]
    exact mul_le_mul ha hb (abs_nonneg b) hK
  exact mul_le_mul hab ht_i (pow_nonneg ht i) (sq_nonneg K)

theorem normalized_variance_fourth_remainder
    {t a b c d A B C D M S K : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK : 1 ≤ K)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hc : |c| ≤ K) (hd : |d| ≤ K)
    (hm : |M-(1+a*t+b*t^2+c*t^3+d*t^4)| ≤ K*t^5)
    (hs : |S-(1+A*t+B*t^2+C*t^3+D*t^4)| ≤ K*t^5) :
    |(2*S-2*M^2)-
      (2*(A-2*a)*t+2*(B-2*b-a^2)*t^2+2*(C-2*c-2*a*b)*t^3+
        2*(D-2*d-2*a*c-b^2)*t^4)| ≤ 44*K^2*t^5 := by
  let P := 1+a*t+b*t^2+c*t^3+d*t^4
  let Q := 1+A*t+B*t^2+C*t^3+D*t^4
  let W := 1+2*a*t+(2*b+a^2)*t^2+(2*c+2*a*b)*t^3+(2*d+2*a*c+b^2)*t^4
  have hK0 : 0 ≤ K := by linarith
  have h1 : |a*t| ≤ K := by simpa only [pow_one] using abs_term_const ht ht1 hK0 ha 1
  have h2 := abs_term_const ht ht1 hK0 hb 2
  have h3 := abs_term_const ht ht1 hK0 hc 3
  have h4 := abs_term_const ht ht1 hK0 hd 4
  have hP : |P| ≤ 5*K := by
    unfold P
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
      (abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4).1,(abs_le.mp h4).2,hK]
  have ht5 : t^5 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 5
  have hMP : |M-P| ≤ K*t^5 := hm
  have hMP' : |M-P| ≤ K := hMP.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht5 hK0])
  have hM : |M| ≤ 6*K := by
    rw [show M=(M-P)+P by ring]
    exact (abs_add_le _ _).trans (by linarith only [hMP',hP])
  have hMP2 : |M+P| ≤ 11*K := (abs_add_le _ _).trans (by linarith only [hM,hP])
  have hM2 : |M^2-P^2| ≤ 11*K^2*t^5 := by
    rw [show M^2-P^2=(M-P)*(M+P) by ring,abs_mul]
    have h := mul_le_mul hMP hMP2 (abs_nonneg _) (by positivity)
    nlinarith only [h]
  have h5a := abs_prod_term ht ht1 hK0 ha hd 5 (by decide)
  have h5b := abs_prod_term ht ht1 hK0 hb hc 5 (by decide)
  have h6a := abs_prod_term ht ht1 hK0 hb hd 6 (by decide)
  have h6b := abs_prod_term ht ht1 hK0 hc hc 6 (by decide)
  have h7 := abs_prod_term ht ht1 hK0 hc hd 7 (by decide)
  have h8 := abs_prod_term ht ht1 hK0 hd hd 8 (by decide)
  have hpoly : |P^2-W| ≤ 10*K^2*t^5 := by
    rw [show P^2-W=2*a*d*t^5+2*b*c*t^5+2*b*d*t^6+c*c*t^6+2*c*d*t^7+d*d*t^8 by dsimp [P,W]; ring]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h5a).1,(abs_le.mp h5a).2,(abs_le.mp h5b).1,(abs_le.mp h5b).2,
      (abs_le.mp h6a).1,(abs_le.mp h6a).2,(abs_le.mp h6b).1,(abs_le.mp h6b).2,
      (abs_le.mp h7).1,(abs_le.mp h7).2,(abs_le.mp h8).1,(abs_le.mp h8).2]
  have hM3 : |M^2-W| ≤ 21*K^2*t^5 := by
    rw [show M^2-W=(M^2-P^2)+(P^2-W) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hM2,hpoly])
  have he : (2*S-2*M^2)-
    (2*(A-2*a)*t+2*(B-2*b-a^2)*t^2+2*(C-2*c-2*a*b)*t^3+2*(D-2*d-2*a*c-b^2)*t^4)=
      2*(S-Q)-2*(M^2-W) := by dsimp [Q,W]; ring
  rw [he]
  calc
    _  ≤  |2*(S-Q)|+|2*(M^2-W)| := abs_sub _ _
    _  ≤  _ := by
      simp only [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have hs' : |S-Q| ≤ K*t^5 := hs
      have hk : K ≤ K^2 := by nlinarith [mul_nonneg hK0 (sub_nonneg.mpr hK)]
      have hk' := mul_le_mul_of_nonneg_right hk (pow_nonneg ht 5)
      linarith only [hs',hM3,hk']

private theorem abs_scale_tail_term {t K L a : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hK : 1 ≤ K) (hL : |L| ≤ K) (ha : |a| ≤ K) (i j : ℕ) (hi : i ≤ 3) (hj : 5 ≤ j) :
    |L^i*a*t^j| ≤ K^4*t^5 := by
  have hK0 : 0 ≤ K := by linarith
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (pow_nonneg ht j)]
  have hL3 : |L|^i ≤ K^3 := (pow_le_pow_left₀ (abs_nonneg L) hL i).trans (pow_le_pow_right₀ hK hi)
  have h1 : |L|^i*|a| ≤ K^4 := by
    have h := mul_le_mul hL3 ha (abs_nonneg a) (pow_nonneg hK0 3)
    nlinarith only [h]
  exact mul_le_mul h1 (pow_le_pow_of_le_one ht ht1 hj) (pow_nonneg ht j) (pow_nonneg hK0 4)

theorem unscaled_variance_fourth_remainder
    {t L c b a R V K : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hK : 1 ≤ K)
    (hL : |L| ≤ K) (hc : |c| ≤ K) (hb : |b| ≤ K) (ha : |a| ≤ K) (hR : |R| ≤ K)
    (hE : |R-(1+2*L*t+2*L^2*t^2+(4/3)*L^3*t^3)| ≤ K*t^4)
    (hV : |V-(t/2+c*t^2+b*t^3+a*t^4)| ≤ K*t^5) :
    |R*V-(t/2+(c+L)*t^2+(b+2*L*c+L^2)*t^3+
      (a+2*L*b+2*L^2*c+(2/3)*L^3)*t^4)| ≤ 20*K^4*t^5 := by
  let T := t/2+c*t^2+b*t^3+a*t^4
  let E := 1+2*L*t+2*L^2*t^2+(4/3)*L^3*t^3
  have hK0 : 0 ≤ K := by linarith
  have h1 := abs_term_linear ht ht1 hK0 hc 2 (by decide)
  have h2 := abs_term_linear ht ht1 hK0 hb 3 (by decide)
  have h3 := abs_term_linear ht ht1 hK0 ha 4 (by decide)
  have hT : |T| ≤ 4*K*t := by
    unfold T
    apply abs_le.mpr
    have hKt := mul_le_mul_of_nonneg_right hK ht
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
      (abs_le.mp h3).1,(abs_le.mp h3).2,hKt,ht]
  have h1' : |R*(V-T)| ≤ K^2*t^5 := by
    rw [abs_mul]
    have h := mul_le_mul hR (show |V-T| ≤ K*t^5 from hV) (abs_nonneg _) hK0
    nlinarith only [h]
  have h2' : |(R-E)*T| ≤ 4*K^2*t^5 := by
    rw [abs_mul]
    have h := mul_le_mul (show |R-E| ≤ K*t^4 from hE) hT (abs_nonneg _) (by positivity)
    nlinarith only [h]
  have h15 := abs_scale_tail_term ht ht1 hK hL ha 1 5 (by decide) (by decide)
  rw [pow_one] at h15
  have h25 := abs_scale_tail_term ht ht1 hK hL hb 2 5 (by decide) (by decide)
  have h26 := abs_scale_tail_term ht ht1 hK hL ha 2 6 (by decide) (by decide)
  have h35 := abs_scale_tail_term ht ht1 hK hL hc 3 5 (by decide) (by decide)
  have h36 := abs_scale_tail_term ht ht1 hK hL hb 3 6 (by decide) (by decide)
  have h37 := abs_scale_tail_term ht ht1 hK hL ha 3 7 (by decide) (by decide)
  let U := t/2+(c+L)*t^2+(b+2*L*c+L^2)*t^3+(a+2*L*b+2*L^2*c+(2/3)*L^3)*t^4
  have htail : |E*T-U| ≤ 10*K^4*t^5 := by
    rw [show E*T-U=2*L*a*t^5+2*L^2*b*t^5+2*L^2*a*t^6+
      (4/3)*L^3*c*t^5+(4/3)*L^3*b*t^6+(4/3)*L^3*a*t^7 by dsimp [E,T,U]; ring]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp h15).1,(abs_le.mp h15).2,(abs_le.mp h25).1,(abs_le.mp h25).2,
      (abs_le.mp h26).1,(abs_le.mp h26).2,(abs_le.mp h35).1,(abs_le.mp h35).2,
      (abs_le.mp h36).1,(abs_le.mp h36).2,(abs_le.mp h37).1,(abs_le.mp h37).2]
  have hK24 : K^2 ≤ K^4 := pow_le_pow_right₀ hK (by decide)
  have hhK := mul_le_mul_of_nonneg_right hK24 (pow_nonneg ht 5)
  change |R*V-U| ≤ _
  rw [show R*V-U=R*(V-T)+(R-E)*T+(E*T-U) by ring]
  have hh := abs_add_le (R*(V-T)+(R-E)*T) (E*T-U)
  have hh2 := abs_add_le (R*(V-T)) ((R-E)*T)
  nlinarith only [hh,hh2,h1',h2',htail,hhK,show 0 ≤ K^4*t^5 by positivity]

#print axioms normalized_variance_fourth_remainder
#print axioms unscaled_variance_fourth_remainder
end ShellVarianceFourth
