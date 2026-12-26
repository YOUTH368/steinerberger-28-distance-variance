import ScalarD6Grouped
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option warningAsError true

section

open Set
noncomputable section
namespace VarianceDEight

def radialWTerm (j : ℕ) (t : ℝ) :=
  (128/(8+2*(j:ℝ)))*((1-t^17)/17-(t^(8+2*j)-t^17)/(9-2*(j:ℝ)))

def radialJTerm (j : ℕ) (t : ℝ) := -128*(t^(2*j)-t^9)/(9-2*(j:ℝ))

def radialJDTerm (j : ℕ) (t : ℝ) :=
  -128*((2*(j:ℝ))*t^(2*j-1)-9*t^8)/(9-2*(j:ℝ))

theorem odd_denom_abs (j : ℕ) : 1 ≤ |9-2*(j:ℝ)| := by
  rcases le_or_gt j 4 with h|h
  · have hj : (j:ℝ) ≤ 4 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hj : (5:ℝ) ≤ j := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem odd_denom_ne (j : ℕ) : 9-2*(j:ℝ) ≠ 0 := by
  have := odd_denom_abs j
  intro h
  rw [h,abs_zero] at this
  norm_num at this

theorem radialWTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialWTerm j) (t^7*radialJTerm j t) t := by
  have z := hasDerivAt_id t
  have h₁ : HasDerivAt (fun x : ℝ => (1-x^17)/17) (-t^16) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 17)) 17 using 1 <;>
      first | rfl | (norm_num; ring)
  have h₂ : HasDerivAt (fun x : ℝ => (x^(8+2*j)-x^17)/(9-2*(j:ℝ)))
      (((8+2*(j:ℝ))*t^(7+2*j)-17*t^16)/(9-2*(j:ℝ))) t := by
    convert HasDerivAt.div_const (HasDerivAt.sub (z.pow (8+2*j)) (z.pow 17)) (9-2*(j:ℝ)) using 1 <;> try rfl
    have he : 8+2*j-1=7+2*j := by omega
    simp [he]
  have K := HasDerivAt.const_mul (128/(8+2*(j:ℝ))) (h₁.sub h₂)
  unfold radialWTerm radialJTerm
  convert K using 1 <;> try rfl
  rw [pow_add,show t^16=t^7*t^9 by ring]
  have hj : 0 < 8+2*(j:ℝ) := by positivity
  field_simp [hj.ne',odd_denom_ne j]
  ring

theorem radialJTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (radialJTerm j) (radialJDTerm j t) t := by
  have z := hasDerivAt_id t
  have h := HasDerivAt.div_const (HasDerivAt.const_mul (-128)
    (HasDerivAt.sub (z.pow (2*j)) (z.pow 9))) (9-2*(j:ℝ))
  convert h using 1 <;> try rfl
  norm_num [radialJDTerm]

theorem radialWTerm_nonneg_le (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ radialWTerm j t ∧ radialWTerm j t ≤ 1 := by
  have hmono : AntitoneOn (radialWTerm j) (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ =>
      (radialWTerm_deriv j x).continuousAt.continuousWithinAt)
      (fun x _ => (radialWTerm_deriv j x).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    change x ∈ Ioo (0:ℝ) 1 at hx
    rw [(radialWTerm_deriv j x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1.le _)
    unfold radialJTerm
    rcases le_or_gt j 4 with hj|hj
    · have hcast : (j:ℝ) ≤ 4 := by exact_mod_cast hj
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      have hpow : x^9 ≤ x^(2*j) := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
    · have hcast : (5:ℝ) ≤ j := by exact_mod_cast hj
      apply div_nonpos_of_nonneg_of_nonpos _ (by linarith)
      have hpow : x^(2*j) ≤ x^9 := pow_le_pow_of_le_one hx.1.le hx.2.le (by omega)
      nlinarith only [hpow]
  have h1 : radialWTerm j 1=0 := by norm_num [radialWTerm]
  have h0 : radialWTerm j 0=128/((8+2*(j:ℝ))*17) := by
    rw [radialWTerm,zero_pow (by decide : (17:ℕ) ≠ 0),zero_pow (by omega : 8+2*j ≠ 0)]
    rw [sub_self,zero_div,sub_zero,sub_zero,div_mul_div_comm,mul_one]
  refine ⟨h1 ▸ hmono ⟨ht₀,ht₁⟩ (by norm_num) ht₁,?_⟩
  have h := hmono (by norm_num : (0:ℝ)∈Icc 0 1) ⟨ht₀,ht₁⟩ ht₀
  rw [h0] at h
  apply h.trans
  have hden : 0 < (8+2*(j:ℝ))*17 := by positivity
  apply (div_le_one hden).mpr
  linarith [show (0:ℝ) ≤ j by positivity]

theorem radialJTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJTerm j t| ≤ 128 := by
  unfold radialJTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hd : |t^(2*j)-t^9|≤1 := abs_le.mpr ⟨by linarith [(hp (2*j)).1,(hp 9).2],
    by linarith [(hp (2*j)).2,(hp 9).1]⟩
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hn,hd]

theorem radialJDTerm_bound (j : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 2432 := by
  have hcoef : 2*(j:ℝ)+9 ≤ 19*|9-2*(j:ℝ)| := by
    rcases le_or_gt j 4 with h|h
    · have hj : (j:ℝ) ≤ 4 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hj : (5:ℝ) ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |9*t^8|≤9 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]

theorem radialJDTerm_tail_bound (j : ℕ) (hj : 16 ≤ j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |radialJDTerm j t| ≤ 256 := by
  have hcoef : 2*(j:ℝ)+9 ≤ 2*|9-2*(j:ℝ)| := by
    have hj' : (16:ℝ) ≤ j := by exact_mod_cast hj
    rw [abs_of_nonpos (by linarith)]
    linarith
  unfold radialJDTerm
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤128)]
  have hn := odd_denom_abs j
  have hp (n : ℕ) : 0 ≤ t^n ∧ t^n ≤ 1 := ⟨pow_nonneg ht₀ _,by simpa using pow_le_pow_left₀ ht₀ ht₁ n⟩
  have hA : |2*(j:ℝ)*t^(2*j-1)| ≤ 2*j := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hp _).2
  have hB : |9*t^8|≤9 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num) (hp _).2
  have hC := (abs_sub _ _).trans (add_le_add hA hB)
  apply (div_le_iff₀ (by linarith : 0 < |9-2*(j:ℝ)|)).mpr
  linarith only [hcoef,hC]


#print axioms radialJDTerm_tail_bound
#print axioms radialWTerm_deriv
#print axioms radialJTerm_deriv
#print axioms radialWTerm_nonneg_le
#print axioms radialJTerm_bound
#print axioms radialJDTerm_bound
end VarianceDEight

end
end

section

namespace VarianceDEight
open VarianceDSix

/-- The coefficient obtained by expanding the four Fourier bands of the
normalized sine-to-the-sixth weight. This lemma does not yet identify it
with the eight-dimensional geometric angular integral. -/
def rawAngularCoeff (j : ℕ) : ℚ :=
  binCoeff j ^ 2 -
    (if 1 ≤ j then (3/2)*binCoeff (j-1)*binCoeff (j+1) else 0) +
    (if 2 ≤ j then (3/5)*binCoeff (j-2)*binCoeff (j+2) else 0) -
    (if 3 ≤ j then (1/10)*binCoeff (j-3)*binCoeff (j+3) else 0)

def angularCoeffEight : ℕ → ℚ
  | 0 => 1
  | j+1 => angularCoeffEight j * ((2*(j:ℚ)-1)*(2*(j:ℚ)-7)/((16+4*(j:ℚ))*((j:ℚ)+1)))

theorem odd_linear_ne (n : ℕ) : 2*(n:ℚ)-1 ≠ 0 := by
  rcases n with _|n
  · norm_num
  · push_cast
    have : (0:ℚ) ≤ n := by positivity
    linarith

theorem rawAngularCoeff_factor (n : ℕ) :
    rawAngularCoeff (n+3) = binCoeff (n+3)^2 *
      (-630/(((n:ℚ)+4)*((n:ℚ)+5)*((n:ℚ)+6)*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(2*(n:ℚ)+3))) := by
  unfold rawAngularCoeff
  rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]
  rw [show n+3-1=n+2 by omega,show n+3-2=n+1 by omega,show n+3-3=n by omega]
  change binCoeff (n+3)^2 -
     (3/2)*binCoeff (n+2)*binCoeff (n+4) +
     (3/5)*binCoeff (n+1)*binCoeff (n+5) -
     (1/10)*binCoeff n*binCoeff (n+6) = _
  simp only [binCoeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hA : (n:ℚ)+1 ≠ 0 := by positivity
  have hB : (n:ℚ)+2 ≠ 0 := by positivity
  have hC : (n:ℚ)+3 ≠ 0 := by positivity
  have hD : (n:ℚ)+4 ≠ 0 := by positivity
  have hE : (n:ℚ)+5 ≠ 0 := by positivity
  have hF : (n:ℚ)+6 ≠ 0 := by positivity
  have hG : 2*(n:ℚ)+1 ≠ 0 := by positivity
  have hH : 2*(n:ℚ)+3 ≠ 0 := by positivity
  field_simp [hA,hB,hC,hD,hE,hF,hG,hH,odd_linear_ne n]
  ring

theorem rawAngularCoeff_eq (n : ℕ) : rawAngularCoeff n = angularCoeffEight n := by
  induction n with
  | zero => norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
  | succ n ih =>
    rcases n with _| ⟨_|⟨_|n⟩⟩
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · norm_num [rawAngularCoeff,binCoeff,angularCoeffEight]
    · rw [show n+1+1+1+1 = (n+1)+3 by omega,rawAngularCoeff_factor,
        show angularCoeffEight ((n+1)+3)=angularCoeffEight (n+3) *
          ((2*((n+3:ℕ):ℚ)-1)*(2*((n+3:ℕ):ℚ)-7)/
            ((16+4*((n+3:ℕ):ℚ))*(((n+3:ℕ):ℚ)+1))) from rfl,
        ← ih,show n+1+1+1=n+3 by omega,rawAngularCoeff_factor,
        show binCoeff ((n+1)+3)=binCoeff (n+3)*((((n+3:ℕ):ℚ)-1/2)/(((n+3:ℕ):ℚ)+1)) from rfl]
      push_cast
      have hp₁ : 2*(n:ℚ)+1 ≠ 0 := by positivity
      have hp₂ : 2*(n:ℚ)+3 ≠ 0 := by positivity
      have hp₃ : 2*(n:ℚ)+5 ≠ 0 := by positivity
      have hp₄ : 2*((n:ℚ)+1)-1 ≠ 0 := by linarith
      have ho' : -1+(n:ℚ)*2 ≠ 0 := by convert odd_linear_ne n using 1; ring
      field_simp [odd_linear_ne n,ho',hp₁,hp₂,hp₃,hp₄]
      ring_nf
      field_simp [ho']
      ring

#print axioms rawAngularCoeff_factor
#print axioms rawAngularCoeff_eq
end VarianceDEight
end

section

open scoped BigOperators
open Set
namespace VarianceDEight
open Stein28Even

/-- Arithmetic-only certificate for the sixteen-term stationarity polynomial.
The equality with an actual geometric variance is not asserted here. -/
def eightF : List ℚ :=
  [(-5682586840523390771803460431433:ℚ)/5704427701027032306735164424192,
  0,
  (269991928487815:ℚ)/70368744177664,
  0,
  (-9771242847313073:ℚ)/2814749767106560,
  0,
  (9771242847313073:ℚ)/13510798882111488,
  0,
  (93082869036951474029:ℚ)/5836665117072162816,
  (-49687107401262810619958218883903:ℚ)/950737950171172051122527404032,
  (512042371988111363957:ℚ)/11529215046068469760,
  0,
  (-27064292929114639709411:ℚ)/2490310449950789468160,
  0,
  (349662034864557034709531:ℚ)/99612417998031578726400,
  0,
  (-10536268709668260460553861:ℚ)/1062532458645670173081600,
  (495796725705307424319785911542473:ℚ)/8556641551540548460102746636288,
  (-2854705179178822842804645283:ℚ)/30600934808995300984750080,
  (18844539774964929:ℚ)/351843720888320,
  (-433197706407892944959278943:ℚ)/136004154706645782154444800,
  (-425049063813097843:ℚ)/50665495807918080,
  (491293186330111225568404967:ℚ)/362677745884388752411852800,
  (64908970335990311:ℚ)/40532396646334464,
  (-285203190917532899984553711559:ℚ)/17408531802450660115768934400,
  (68265392253686842243:ℚ)/1729382256910270464,
  (-1290419089471488046063614610378937:ℚ)/35652673131418951917094777651200,
  (4325050106669503558529:ℚ)/311288806243848683520,
  (-12497247286024265567999093681:ℚ)/1782633656570947595854738882560,
  (-800279445974446735367:ℚ)/553402322211286548480,
  (11099392178163726976477954207:ℚ)/23768448754279301278063185100800,
  (343136037086830844399:ℚ)/2213609288845146193920,
  (-5562549961081292628125639:ℚ)/278536508839210561852302950400,
  (-1028047116721189510547:ℚ)/170005193383307227693056,
  (-1490797:ℚ)/30923764531200,
  (-53013878062481893039:ℚ)/226673591177742970257408,
  (2049590256312790294158887:ℚ)/53479009697128427875642166476800,
  (-472267198975901633431:ℚ)/18133887294219437620592640,
  (183865608535385155520701:ℚ)/7130534626283790383418955530240,
  (-997376581318557701659:ℚ)/217606647530633251447111680,
  (171709289:ℚ)/10555311626649600,
  (-19806744069712391048621:ℚ)/18569100589280704123486863360,
  (1596354559:ℚ)/168884986026393600,
  (-4476103749830116881631:ℚ)/14855280471424563298789490688,
  (18875834411:ℚ)/4053239664633446400,
  (-210333671993824757176103:ℚ)/2139160387885137115025686659072,
  (40474297519:ℚ)/16212958658533785600,
  (-512029259560749991802359:ℚ)/14261069252567580766837911060480,
  (158836229111:ℚ)/276701161105643274240,
  (-61544173067282684233:ℚ)/3713820117856140824697372672,
  (-318468983037:ℚ)/3689348814741910323200,
  (-108885844657500133643:ℚ)/14855280471424563298789490688,
  (5041411819591:ℚ)/265633114661417543270400,
  (-7388682316044651925775:ℚ)/2139160387885137115025686659072,
  (-9265847778073:ℚ)/3187597375937010519244800,
  (-544429223287500668215:ℚ)/316912650057057350374175801344,
  (10506078329791:ℚ)/68002077353322891077222400,
  0,
  (2329235744221:ℚ)/290142196707511001929482240,
  0,
  (4456666354843:ℚ)/3868562622766813359059763200,
  0,
  (306771747677927:ℚ)/1253414289776447528335363276800,
  0,
  (28480927238683:ℚ)/445658414142736898963684720640,
  0,
  (201496126597913:ℚ)/10695801939425685575128433295360,
  0,
  (51155103171983:ℚ)/8556641551540548460102746636288,
  0,
  (611607283:ℚ)/309485009821345068724781056,
  0,
  (2054351882035:ℚ)/3208740581827705672538529988608,
  0,
  (34493775625:ℚ)/178263365657094759585473888256,
  0,
  (28974771525:ℚ)/633825300114114700748351602688]

def wTerm8 (j : ℕ) : List ℚ :=
  let q := angularCoef 8 j * (128/(8+2*(j:ℚ)))
  let k := 9-2*(j:ℚ)
  pAdd (mono6 0 (q/17))
    (pAdd (mono6 (8+2*j) (-q/k)) (mono6 17 (q/k-q/17)))

def wTrunc8 : List ℚ := (List.range 16).foldl (fun acc j => pAdd acc (wTerm8 j)) [0]

def nTrunc8 : List ℚ :=
  let u := pAdd [1] (mono6 8 (-1))
  let v := pAdd [1] (mono6 10 (-1))
  pAdd (pScale (pMul v (pMul u (pMul u u))) (8/5)) (pScale (pMul wTrunc8 wTrunc8) (-1))

def fTrunc8 : List ℚ :=
  let u := pAdd [1] (mono6 8 (-1))
  pAdd (pMul u ((derivCoeffs nTrunc8).drop 7)) (pScale nTrunc8 34)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem eight_coefficient_tail_arithmetic :
    |angularCoef 8 16| * (256/15:ℚ) < 2/1000000000 ∧
    (∑ j ∈ Finset.range 16, |angularCoef 8 j|) + (2/1000000000:ℚ) < 2 := by
  decide +kernel

theorem eight_polynomial_arithmetic :
    fTrunc8.take 77 = eightF ∧ (fTrunc8.drop 77).all (fun c => c == 0) = true ∧
      ((derivCoeffs nTrunc8).take 7).all (fun c => c == 0) = true := by
  decide +kernel

theorem eight_horner_left :
    meshCert (eightF.map (fun c => -c)) 0 (61/100) (1/100) 7 = true := by
  decide +kernel

theorem eight_horner_mid :
    meshCert (derivCoeffs eightF) (61/100) (65/100) (1/2) 0 = true := by
  decide +kernel

theorem eight_horner_right :
    meshCert eightF (65/100) (17/20) (1/100) 7 = true := by
  decide +kernel

theorem eight_horner_bracket :
    meshCert (eightF.map (fun c => -c)) (6264/10000) (6264/10000) (1/100000) 0 = true ∧
    meshCert eightF (6265/10000) (6265/10000) (1/100000) 0 = true := by
  decide +kernel

theorem eight_cutoff_rational :
    let B := (8/5:ℚ)-(134217728/(34459425*(314160/100000)))^2
    let A := (2:ℚ)-(65536/(15015*(314159/100000)))^2
    let s := (17/20:ℚ)
    B < 63/1000 ∧ 0 < A ∧ (66/1000:ℚ)^4*(1-s^8)^5 < (A*(4/5)*(1-s^10))^4 := by
  decide +kernel

#print axioms eight_coefficient_tail_arithmetic
#print axioms eight_polynomial_arithmetic
#print axioms eight_horner_left
#print axioms eight_horner_mid
#print axioms eight_horner_right
#print axioms eight_horner_bracket
#print axioms eight_cutoff_rational
end VarianceDEight
end

section

open Set
noncomputable section
namespace VarianceDEight

theorem angularCoeffEight_eq_even (n : ℕ) : angularCoeffEight n = Stein28Even.angularCoef 8 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [angularCoeffEight,Stein28Even.angularCoef,ih]
    congr 1
    have H : 0 < (16+4*(n:ℚ))*((n:ℚ)+1) := by positivity
    have H' : 0 < 2*(8+2*(n:ℚ))*((n:ℚ)+1) := by positivity
    norm_num only [Nat.cast_ofNat]
    field_simp [H.ne',H'.ne']
    ring

theorem eight_angular_tail_absolute :
    Summable (fun j : ℕ => |(Stein28Even.angularCoef 8 (16+j) : ℝ)|) ∧
      (∑' j : ℕ, |(Stein28Even.angularCoef 8 (16+j) : ℝ)|) < 2/1000000000 := by
  let v (j : ℕ) := (Stein28Even.angularCoef 8 (16+j) : ℝ)
  have hr (j : ℕ) : |v (j+1)| ≤
      |v j| * (((16+j:ℕ):ℝ)/((16+j+1:ℕ):ℝ))^2 := by
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have h := Stein28Even.angular_ratio_upper (8:ℝ) (((16+j:ℕ):ℝ)) (by norm_num)
      (by push_cast; linarith) (by push_cast; linarith)
    have he : v (j+1) = v j *
      ((2*(((16+j:ℕ):ℝ))-1)*(2*(((16+j:ℕ):ℝ))-8+1) /
        (2*(8+2*(((16+j:ℕ):ℝ)))*((((16+j:ℕ):ℝ))+1))) := by
      dsimp [v]
      rw [show 16+(j+1) = (16+j)+1 by omega, Stein28Even.angularCoef]
      push_cast
      norm_num
    rw [he, abs_mul]
    have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (v j))
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  obtain ⟨hS,hT⟩ := Stein28Even.angular_tail_tsum_bound v 16 (by decide) hr
  have hrat : |v 0| * (256/15 : ℝ) < 2/1000000000 := by
    have hh := (Rat.cast_lt (K:=ℝ)).2 eight_coefficient_tail_arithmetic.1
    push_cast at hh
    simpa [v] using hh
  refine ⟨hS, hT.trans_lt ?_⟩
  norm_num at hT ⊢
  nlinarith


def eightC (j : ℕ) : ℝ := (angularCoeffEight j:ℝ)

theorem eightC_abs_summable : Summable (fun j => |eightC j|) := by
  apply (summable_nat_add_iff 16).mp
  simpa only [eightC,angularCoeffEight_eq_even,add_comm] using eight_angular_tail_absolute.1

theorem eightC_abs_tsum_bound : (∑' j, |eightC j|) < 2 := by
  have htail : (∑' j : ℕ, |eightC (j+16)|)<2/1000000000 := by
    simpa only [eightC,angularCoeffEight_eq_even,add_comm] using eight_angular_tail_absolute.2
  have hfin := (Rat.cast_lt (K:=ℝ)).2 eight_coefficient_tail_arithmetic.2
  push_cast at hfin
  rw [← eightC_abs_summable.sum_add_tsum_nat_add 16]
  have hfin' : (∑ j ∈ Finset.range 16, |eightC j|)+(2/1000000000:ℝ)<2 := by
    simpa only [eightC,angularCoeffEight_eq_even] using hfin
  linarith only [htail,hfin']

def seriesW (t : ℝ) := ∑' j : ℕ, eightC j * radialWTerm j t
def seriesJ (t : ℝ) := ∑' j : ℕ, eightC j * radialJTerm j t
def seriesJD (t : ℝ) := ∑' j : ℕ, eightC j * radialJDTerm j t
def truncW (t : ℝ) := ∑ j ∈ Finset.range 16, eightC j * radialWTerm j t
def truncJ (t : ℝ) := ∑ j ∈ Finset.range 16, eightC j * radialJTerm j t
def truncJD (t : ℝ) := ∑ j ∈ Finset.range 16, eightC j * radialJDTerm j t

theorem eightC_summable_mul (u : ℕ → ℝ) {M : ℝ} (h : ∀ j, |u j|≤M) :
    Summable (fun j => |eightC j*u j|) := by
  refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) (eightC_abs_summable.mul_right M)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem eightC_tsum_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑' j, eightC j*u j| ≤ 2*M := by
  have hs := eightC_summable_mul u h
  have hh : (∑' j, |eightC j*u j|) ≤ ∑' j, |eightC j| *M :=
    hs.tsum_le_tsum (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
      (eightC_abs_summable.mul_right M)
  rw [tsum_mul_right] at hh
  exact ((by simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs :
      Summable (fun j => ‖eightC j*u j‖)) : |∑' j, eightC j*u j| ≤ ∑' j, |eightC j*u j|).trans hh).trans
    (mul_le_mul_of_nonneg_right eightC_abs_tsum_bound.le hM)

theorem eightC_finite_envelope (u : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, |u j|≤M) :
    |∑ j ∈ Finset.range 16, eightC j*u j| ≤ 2*M := by
  have h₀ : (∑ j ∈ Finset.range 16, |eightC j|) ≤ ∑' j, |eightC j| :=
    eightC_abs_summable.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range 16, |eightC j*u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range 16, |eightC j| *M := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h₀.trans eightC_abs_tsum_bound.le) hM

theorem eightC_tail_envelope (u : ℕ → ℝ) {M K : ℝ} (hM : ∀ j, |u j|≤M)
    (hK : 0 ≤ K) (hk : ∀ j, |u (j+16)| ≤ K) :
    |(∑' j, eightC j*u j) - (∑ j ∈ Finset.range 16, eightC j*u j)| ≤ K*(2/1000000000) := by
  have htail : Summable (fun j : ℕ => |eightC (j+16)|) ∧
      (∑' j : ℕ, |eightC (j+16)|)<2/1000000000 := by
    simpa only [eightC,angularCoeffEight_eq_even,add_comm] using eight_angular_tail_absolute
  have hs := (eightC_summable_mul u hM).of_abs
  rw [← hs.sum_add_tsum_nat_add 16,add_sub_cancel_left]
  have hn : Summable (fun j : ℕ => ‖eightC (j+16)*u (j+16)‖) := by
    refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (htail.1.mul_right K)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
  calc
    _ ≤ ∑' j : ℕ, ‖eightC (j+16)*u (j+16)‖ := by rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hn
    _ ≤ ∑' j : ℕ, |eightC (j+16)| *K := hn.tsum_le_tsum (fun j => by
      rw [Real.norm_eq_abs,abs_mul]; exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)) (htail.1.mul_right _)
    _ ≤ _ := by rw [tsum_mul_right]; linarith only [mul_le_mul_of_nonneg_right htail.2.le hK]

theorem seriesW_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesW (t^7*seriesJ t) t := by
  have hS := eightC_abs_summable.mul_right 128
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖eightC j*(x^7*radialJTerm j x)‖ ≤ |eightC j| *128 := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := mul_le_mul (show x^7≤1 by simpa using pow_le_pow_left₀ hx.1.le hx.2.le 7)
      (radialJTerm_bound j hx.1.le hx.2.le) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have hw := (eightC_summable_mul (fun j => radialWTerm j t) (fun j => by
    have h := radialWTerm_nonneg_le j ht.1.le ht.2.le
    rw [abs_of_nonneg h.1]; exact h.2)).of_abs
  have H := hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialWTerm_deriv j x).const_mul (eightC j)) hB ht hw ht
  have he : (∑' j : ℕ, eightC j*(t^7*radialJTerm j t)) = t^7*seriesJ t := by
    rw [seriesJ, ← tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  rw [he] at H
  exact H

theorem seriesJ_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt seriesJ (seriesJD t) t := by
  have hS := eightC_abs_summable.mul_right 2432
  have hB (j : ℕ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ‖eightC j*radialJDTerm j x‖ ≤ |eightC j| *2432 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (radialJDTerm_bound j hx.1.le hx.2.le) (abs_nonneg _)
  have hj := (eightC_summable_mul (fun j => radialJTerm j t)
    (fun j => radialJTerm_bound j ht.1.le ht.2.le)).of_abs
  exact hasDerivAt_tsum_of_isPreconnected hS isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun j x _ => (radialJTerm_deriv j x).const_mul (eightC j)) hB ht hj ht


theorem truncW_deriv (t : ℝ) : HasDerivAt truncW (t^7*truncJ t) t := by
  have h := HasDerivAt.fun_sum (u:=Finset.range 16)
    (fun j _ => (radialWTerm_deriv j t).const_mul (eightC j))
  unfold truncW truncJ
  convert h using 1 <;> try rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem truncJ_deriv (t : ℝ) : HasDerivAt truncJ (truncJD t) t := by
  exact HasDerivAt.fun_sum (u:=Finset.range 16)
    (fun j _ => (radialJTerm_deriv j t).const_mul (eightC j))

theorem series_trunc_envelopes {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    |seriesW t| ≤ 2 ∧ |truncW t| ≤ 2 ∧ |seriesJ t| ≤ 256 ∧
    |truncJ t| ≤ 256 ∧ |truncJD t| ≤ 4864 ∧
    |seriesW t-truncW t| ≤ 2/1000000000 ∧ |seriesJ t-truncJ t| ≤ 256/1000000000 ∧
    |seriesJD t-truncJD t| ≤ 512/1000000000 := by
  have hW (j : ℕ) : |radialWTerm j t|≤1 := by
    have h := radialWTerm_nonneg_le j ht₀ ht₁
    rw [abs_of_nonneg h.1]; exact h.2
  have hJ (j : ℕ) := radialJTerm_bound j ht₀ ht₁
  have hJD (j : ℕ) := radialJDTerm_bound j ht₀ ht₁
  have hd (j : ℕ) := radialJDTerm_tail_bound (j+16) (by omega) ht₀ ht₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [seriesW] using eightC_tsum_envelope _ (by norm_num) hW
  · simpa [truncW] using eightC_finite_envelope _ (by norm_num) hW
  · simpa only [seriesJ,show (2:ℝ)*128=256 by norm_num] using eightC_tsum_envelope _ (by norm_num) hJ
  · simpa only [truncJ,show (2:ℝ)*128=256 by norm_num] using eightC_finite_envelope _ (by norm_num) hJ
  · simpa only [truncJD,show (2:ℝ)*2432=4864 by norm_num] using eightC_finite_envelope _ (by norm_num) hJD
  · simpa [seriesW,truncW] using eightC_tail_envelope _ hW (by norm_num) (fun j => hW (j+16))
  · exact (eightC_tail_envelope _ hJ (by norm_num) (fun j => hJ (j+16))).trans (by norm_num)
  · exact (eightC_tail_envelope _ hJD (by norm_num) hd).trans (by norm_num)

#print axioms truncW_deriv
#print axioms truncJ_deriv
#print axioms series_trunc_envelopes

#print axioms eightC_abs_tsum_bound
#print axioms eightC_finite_envelope
#print axioms eightC_tail_envelope
#print axioms seriesW_deriv
#print axioms seriesJ_deriv
end VarianceDEight

end
end

section

noncomputable section
namespace VarianceDEight

def varianceNumeratorUser (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  (8/5)*(1-t^10)*(1-t^8)^3-(W t)^2

def stationBase (t : ℝ) : ℝ :=
  (1-t^8)*((8/5)*(-10*t^2*(1-t^8)^3-24*(1-t^10)*(1-t^8)^2)) +
    34*((8/5)*(1-t^10)*(1-t^8)^3)

def stationF (W J : ℝ → ℝ) (t : ℝ) : ℝ :=
  stationBase t - 2*(1-t^8)*W t*J t - 34*(W t)^2

theorem varianceNumeratorUser_deriv (W J : ℝ → ℝ) {t : ℝ}
    (hW : HasDerivAt W (t^7*J t) t) :
    HasDerivAt (varianceNumeratorUser W)
      (t^7*((8/5)*(-10*t^2*(1-t^8)^3-24*(1-t^10)*(1-t^8)^2)-2*W t*J t)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 10)
  have b := HasDerivAt.pow (HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 8)) 3
  have h := (HasDerivAt.const_mul (8/5:ℝ) (HasDerivAt.mul a b)).sub (hW.pow 2)
  convert h using 1 <;> try rfl
  · funext x
    simp only [varianceNumeratorUser,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,id_eq]
    ring
  · norm_num [Pi.pow_apply,Pi.sub_apply]
    ring

theorem stationF_deriv (W J : ℝ → ℝ) {t j f₀ : ℝ}
    (hW : HasDerivAt W (t^7*J t) t) (hJ : HasDerivAt J j t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    HasDerivAt (stationF W J) (f₀-52*t^7*W t*J t-
      2*(1-t^8)*(t^7*(J t)^2+W t*j)) t := by
  have z := hasDerivAt_id t
  have a := HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (z.pow 8)
  have h := (hF₀.sub (HasDerivAt.mul (HasDerivAt.mul (HasDerivAt.const_mul 2 a) hW) hJ)).sub (HasDerivAt.const_mul 34 (hW.pow 2))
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

theorem eight_station_approx_real (W J WT JT : ℝ → ℝ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hWT : |WT t| ≤ 2) (hJT : |JT t| ≤ 256)
    (hWTail : |W t-WT t| ≤ 2/1000000000)
    (hJTail : |J t-JT t| ≤ 256/1000000000) :
    |stationF W J t-stationF WT JT t| ≤ 1/100000 := by
  have hc : 0 ≤ 1-t^8 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 8)
  have hc' : 1-t^8 ≤ 1 := by linarith [pow_nonneg ht₀ 8]
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hW hWT hWTail hWTail (by norm_num) (by norm_num) (by norm_num)
  have he : stationF W J t-stationF WT JT t =
      -(2*(1-t^8))*(W t*J t-WT t*JT t)-34*(W t*W t-WT t*WT t) := by
    unfold stationF
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hc),
    abs_of_nonneg (by norm_num : (0:ℝ)≤34)]
  have h2 := mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤34 by norm_num)
  have h3 : (2*(1-t^8))*|W t*J t-WT t*JT t| ≤ 2*(2*(256/1000000000:ℝ)+(2/1000000000)*256) := by
    apply mul_le_mul _ hM (abs_nonneg _) (by norm_num)
    linarith
  linarith only [h3,h2]

theorem eight_station_deriv_approx_real (W J WT JT : ℝ → ℝ) {t j jt f₀ : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hW : |W t| ≤ 2) (hJ : |J t| ≤ 256) (hJT : |JT t| ≤ 256) (hjt : |jt| ≤ 4864)
    (hWTail : |W t-WT t| ≤ 2/1000000000)
    (hJTail : |J t-JT t| ≤ 256/1000000000)
    (hJDTail : |j-jt| ≤ 512/1000000000)
    (hDW : HasDerivAt W (t^7*J t) t) (hDJ : HasDerivAt J j t)
    (hDWT : HasDerivAt WT (t^7*JT t) t) (hDJT : HasDerivAt JT jt t)
    (hF₀ : HasDerivAt stationBase f₀ t) :
    |deriv (stationF W J) t-deriv (stationF WT JT) t| ≤ 1/1000 := by
  rw [(stationF_deriv W J hDW hDJ hF₀).deriv,(stationF_deriv WT JT hDWT hDJT hF₀).deriv]
  have hc : 0 ≤ 1-t^8 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ ht₀ ht₁ 8)
  have hc' : 1-t^8 ≤ 1 := by linarith [pow_nonneg ht₀ 8]
  have ht : t^7 ≤ 1 := by simpa using pow_le_pow_left₀ ht₀ ht₁ 7
  have hM := abs_mul_sub_bound hW hJT hWTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hS := abs_mul_sub_bound hJ hJT hJTail hJTail (by norm_num) (by norm_num) (by norm_num)
  have hN := abs_mul_sub_bound hW hjt hWTail hJDTail (by norm_num) (by norm_num) (by norm_num)
  have he : (f₀-52*t^7*W t*J t-2*(1-t^8)*(t^7*(J t)^2+W t*j))-
      (f₀-52*t^7*WT t*JT t-2*(1-t^8)*(t^7*(JT t)^2+WT t*jt)) =
      -(52*t^7)*(W t*J t-WT t*JT t)-2*(1-t^8)*
        (t^7*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)) := by ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 52*t^7),
    abs_of_nonneg (mul_nonneg (by norm_num) hc)]
  have h1 : 52*t^7*|W t*J t-WT t*JT t| ≤ 52*(2*(256/1000000000:ℝ)+(2/1000000000)*256) :=
    mul_le_mul (by linarith) hM (abs_nonneg _) (by norm_num)
  have h2 : |t^7*(J t*J t-JT t*JT t)| ≤ 256*(256/1000000000:ℝ)+(256/1000000000)*256 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg ht₀ _)]
    have h := mul_le_mul ht hS (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using h
  have h3 := (abs_add_le _ _).trans (add_le_add h2 hN)
  have h4 : 2*(1-t^8)*|t^7*(J t*J t-JT t*JT t)+(W t*j-WT t*jt)| ≤
      2*((256*(256/1000000000:ℝ)+(256/1000000000)*256)+(2*(512/1000000000)+(2/1000000000)*4864)) :=
    mul_le_mul (by linarith) h3 (abs_nonneg _) (by norm_num)
  linarith only [h1,h4]

#print axioms varianceNumeratorUser_deriv
#print axioms stationF_deriv
#print axioms eight_station_approx_real
#print axioms eight_station_deriv_approx_real
end VarianceDEight

end
end

section

open Set
open scoped BigOperators
noncomputable section
namespace VarianceDEight
open Stein28Even

theorem hornerEval_fTrunc_eightF (t : ℝ) : hornerEval fTrunc8 t=hornerEval eightF t := by
  rw [← List.take_append_drop 77 fTrunc8,hornerEval_append,eight_polynomial_arithmetic.1,
    hornerEval_zero_list eight_polynomial_arithmetic.2.1]
  ring

theorem hornerEval_nTrunc_deriv_drop (t : ℝ) :
    hornerEval (derivCoeffs nTrunc8) t = t^7*hornerEval ((derivCoeffs nTrunc8).drop 7) t := by
  calc
    _ = hornerEval ((derivCoeffs nTrunc8).take 7 ++ (derivCoeffs nTrunc8).drop 7) t := by
      rw [List.take_append_drop]
    _ = _ := by
      rw [hornerEval_append,hornerEval_zero_list eight_polynomial_arithmetic.2.2,zero_add]
      have h : 7 ≤ (derivCoeffs nTrunc8).length := by decide +kernel
      rw [List.length_take,min_eq_left h]

theorem hornerEval_wTerm8 (j : ℕ) (t : ℝ) :
    hornerEval (wTerm8 j) t =
      (angularCoef 8 j : ℝ)*(128/(8+2*(j:ℝ)))*
        ((1-t^17)/17-(t^(8+2*j)-t^17)/(9-2*(j:ℝ))) := by
  simp only [wTerm8,hornerEval_pAdd,hornerEval_mono6,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_natCast,pow_zero,mul_one]
  ring

theorem hornerEval_wTrunc8 (t : ℝ) :
    hornerEval wTrunc8 t =
      ∑ j ∈ Finset.range 16, (angularCoef 8 j : ℝ)*(128/(8+2*(j:ℝ)))*
        ((1-t^17)/17-(t^(8+2*j)-t^17)/(9-2*(j:ℝ))) := by
  have h (n : ℕ) : hornerEval ((List.range n).foldl (fun acc j => pAdd acc (wTerm8 j)) [0]) t =
      ∑ j ∈ Finset.range n, hornerEval (wTerm8 j) t := by
    induction n with
    | zero => simp [hornerEval]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hornerEval_pAdd,ih,
        Finset.sum_range_succ]
  rw [wTrunc8,h]
  exact Finset.sum_congr rfl fun j _ => hornerEval_wTerm8 j t

theorem hornerEval_nTrunc8 (t : ℝ) :
    hornerEval nTrunc8 t = (8/5)*(1-t^10)*(1-t^8)^3-(hornerEval wTrunc8 t)^2 := by
  simp only [nTrunc8,hornerEval_pAdd,hornerEval_pScale,hornerEval_pMul,hornerEval_mono6,
    hornerEval,Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,mul_zero,add_zero]
  ring

theorem hornerEval_eightF_of_numerator_deriv {t a : ℝ} (ht : t ≠ 0)
    (hN : HasDerivAt (hornerEval nTrunc8) (t^7*a) t) :
    hornerEval eightF t = (1-t^8)*a+34*hornerEval nTrunc8 t := by
  have hD := (hornerEval_deriv nTrunc8 t).deriv.symm.trans hN.deriv
  rw [hornerEval_nTrunc_deriv_drop] at hD
  have hcoeff := mul_left_cancel₀ (pow_ne_zero 7 ht) hD
  rw [← hornerEval_fTrunc_eightF,fTrunc8,hornerEval_pAdd,hornerEval_pMul,hornerEval_pScale,hcoeff]
  simp only [hornerEval_pAdd,hornerEval,hornerEval_mono6,Rat.cast_one,add_zero,mul_zero,
    Rat.cast_neg,Rat.cast_ofNat]
  ring

theorem horner_w_eq_trunc (t : ℝ) : hornerEval wTrunc8 t = truncW t := by
  rw [hornerEval_wTrunc8]
  simp only [← angularCoeffEight_eq_even,truncW,eightC,radialWTerm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horner_station_eq_nonzero {t : ℝ} (ht : t ≠ 0) :
    hornerEval eightF t = stationF truncW truncJ t := by
  have hN : hornerEval nTrunc8 = varianceNumeratorUser truncW := by
    funext x
    rw [hornerEval_nTrunc8,horner_w_eq_trunc,varianceNumeratorUser]
  have hder := varianceNumeratorUser_deriv truncW truncJ (truncW_deriv t)
  rw [← hN] at hder
  rw [hornerEval_eightF_of_numerator_deriv ht hder,hN]
  unfold varianceNumeratorUser stationF stationBase
  ring

theorem differentiable_station_base : Differentiable ℝ stationBase := by
  unfold stationBase
  fun_prop

theorem horner_station_eq : hornerEval eightF = stationF truncW truncJ := by
  have h₁ : Continuous (hornerEval eightF) :=
    continuous_iff_continuousAt.mpr fun t => (hornerEval_deriv eightF t).continuousAt
  have h₂ : Continuous (stationF truncW truncJ) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stationF_deriv truncW truncJ (truncW_deriv t) (truncJ_deriv t)
        (differentiable_station_base t).hasDerivAt).continuousAt
  have he : EqOn (hornerEval eightF) (stationF truncW truncJ) ({0}ᶜ : Set ℝ) :=
    fun _ h => horner_station_eq_nonzero (by simpa using h)
  have h := he.closure h₁ h₂
  rw [closure_compl_singleton] at h
  exact funext fun t => h (mem_univ t)

theorem eight_series_horner_approx {t : ℝ} (ht : t ∈ Icc (0:ℝ) (17/20)) :
    |stationF seriesW seriesJ t-hornerEval eightF t|≤1/100000 := by
  have ht₁ : t ≤ 1 := ht.2.trans (by norm_num)
  obtain ⟨hW,hWT,_,hJT,_,hWTail,hJTail,_⟩ := series_trunc_envelopes ht.1 ht₁
  rw [horner_station_eq]
  exact eight_station_approx_real _ _ _ _ ht.1 ht₁ hW hWT hJT hWTail hJTail

theorem eight_series_horner_deriv_approx {t : ℝ} (ht : t ∈ Ioo (61/100:ℝ) (65/100)) :
    |deriv (stationF seriesW seriesJ) t-hornerEval (derivCoeffs eightF) t|≤1/1000 := by
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hW,_,hJ,hJT,hjt,hWTail,hJTail,hJDTail⟩ :=
    series_trunc_envelopes hto.1.le hto.2.le
  rw [← (hornerEval_deriv eightF t).deriv,horner_station_eq]
  exact eight_station_deriv_approx_real _ _ _ _ hto.1.le hto.2.le hW hJ hJT hjt hWTail
    hJTail hJDTail (seriesW_deriv hto) (seriesJ_deriv hto) (truncW_deriv t)
    (truncJ_deriv t) (differentiable_station_base t).hasDerivAt

theorem eight_series_continuous_station :
    ContinuousOn (stationF seriesW seriesJ) (Icc (61/100:ℝ) (65/100)) := by
  intro t ht
  have hto : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (stationF_deriv seriesW seriesJ (seriesW_deriv hto) (seriesJ_deriv hto)
    (differentiable_station_base t).hasDerivAt).continuousAt.continuousWithinAt


#print axioms hornerEval_wTrunc8
#print axioms hornerEval_eightF_of_numerator_deriv
#print axioms eight_series_horner_approx
#print axioms eight_series_horner_deriv_approx
#print axioms eight_series_continuous_station
end VarianceDEight
end
end

section

open Set
noncomputable section
namespace VarianceDEight
open Stein28Even

theorem eight_unique_stationarity_window (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Icc (61/100) (65/100)))
    (hF : ∀ t ∈ Set.Icc 0 (17/20), |F t - hornerEval eightF t| ≤ 1/100000)
    (hF' : ∀ t ∈ Set.Ioo (61/100) (65/100),
      |deriv F t - hornerEval (derivCoeffs eightF) t| ≤ 1/1000)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (17/20)) (hy : y ∈ Set.Icc 0 (17/20))
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  have hL (t : ℝ) (ht : t ∈ Set.Icc 0 (61/100)) : F t < 0 := by
    have hh := meshCert_sound 7 _ 0 (61/100) (1/100) (by norm_num) (by norm_num)
      eight_horner_left t (by simpa using ht)
    rw [hornerEval_neg] at hh
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨ht.1,ht.2.trans (by norm_num)⟩)).2
    linarith
  have hR (t : ℝ) (ht : t ∈ Set.Icc (65/100) (17/20)) : 0 < F t := by
    have hh := meshCert_sound 7 _ (65/100) (17/20) (1/100) (by norm_num) (by norm_num)
      eight_horner_right t (by simpa using ht)
    push_cast at hh
    have h := (abs_le.mp (hF t ⟨(by norm_num : (0:ℝ) ≤ 65/100).trans ht.1,ht.2⟩)).1
    linarith
  have hM : StrictMonoOn F (Set.Icc (61/100) (65/100)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro t ht
    have hh := meshCert_sound 0 _ (61/100) (65/100) (1/2) (by norm_num) (by norm_num)
      eight_horner_mid t (by simpa using (Set.Ioo_subset_Icc_self ht))
    push_cast at hh
    have h := (abs_le.mp (hF' t ht)).1
    linarith
  have locate (t : ℝ) (ht : t ∈ Set.Icc 0 (17/20)) (hFt : F t = 0) :
      t ∈ Set.Icc (61/100) (65/100) := by
    constructor
    · by_contra hh
      linarith [hL t ⟨ht.1,(lt_of_not_ge hh).le⟩]
    · by_contra hh
      linarith [hR t ⟨(lt_of_not_ge hh).le,ht.2⟩]
  exact hM.injOn (locate x hx hFx) (locate y hy hFy) (hFx.trans hFy.symm)

theorem eight_ratio_bracket_sign :
    stationF seriesW seriesJ (6264/10000) < 0 ∧
      0 < stationF seriesW seriesJ (6265/10000) := by
  have hL := meshCert_sound 0 _ (6264/10000) (6264/10000) (1/100000)
    (by norm_num) (by norm_num) eight_horner_bracket.1 (6264/10000) (by norm_num)
  have hR := meshCert_sound 0 _ (6265/10000) (6265/10000) (1/100000)
    (by norm_num) (by norm_num) eight_horner_bracket.2 (6265/10000) (by norm_num)
  rw [hornerEval_neg] at hL
  push_cast at hL hR
  have hAbsL := abs_le.mp (eight_series_horner_approx (t:=6264/10000) (by norm_num))
  have hAbsR := abs_le.mp (eight_series_horner_approx (t:=6265/10000) (by norm_num))
  exact ⟨by linarith only [hL,hAbsL.2],by linarith only [hR,hAbsR.1]⟩

theorem eight_station_root :
    ∃! t : ℝ, t ∈ Icc (0:ℝ) (17/20) ∧ stationF seriesW seriesJ t = 0 := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (6264/10000:ℝ) (6265/10000)) :=
    eight_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (6264/10000:ℝ) ≤ 6265/10000) hc
    eight_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (17/20) :=
    ⟨(by norm_num : (0:ℝ) ≤ 6264/10000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  refine ⟨t,⟨htr,he⟩,?_⟩
  intro y hy
  exact eight_unique_stationarity_window _ eight_series_continuous_station
    (fun _ hx => eight_series_horner_approx hx) (fun _ hx => eight_series_horner_deriv_approx hx)
    hy.1 htr hy.2 he

def optimalRatioEight : ℝ := Classical.choose eight_station_root

theorem optimalRatioEight_spec :
    optimalRatioEight ∈ Icc (0:ℝ) (17/20) ∧ stationF seriesW seriesJ optimalRatioEight = 0 :=
  (Classical.choose_spec eight_station_root).1

theorem optimalRatioEight_bracket : optimalRatioEight ∈ Ioo (6264/10000:ℝ) (6265/10000) := by
  have hc : ContinuousOn (stationF seriesW seriesJ) (Icc (6264/10000:ℝ) (6265/10000)) :=
    eight_series_continuous_station.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (by norm_num : (6264/10000:ℝ) ≤ 6265/10000) hc
    eight_ratio_bracket_sign
  have htr : t ∈ Icc (0:ℝ) (17/20) :=
    ⟨(by norm_num : (0:ℝ) ≤ 6264/10000).trans ht.1.le,
      ht.2.le.trans (by norm_num)⟩
  unfold optimalRatioEight
  rw [← (Classical.choose_spec eight_station_root).2 t ⟨htr,he⟩]
  exact ht

#print axioms eight_station_root
#print axioms optimalRatioEight_bracket
end VarianceDEight
end
end
