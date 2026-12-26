/- SPDX-License-Identifier: MIT -/
-- DRAFT: exact rational and generic geometric transfer for d=6,8;
-- not compiled until MiddleEvenHighCutoff is strictly available.
import MiddleEvenHighCutoff
set_option warningAsError true
noncomputable section
open Set Metric Filter MeasureTheory DistanceVariancePolar VarianceSphereHeight
open scoped ENNReal InnerProductSpace Interval
namespace VarianceMiddleEvenCut

def lowEvenCutoffNumerator : ℕ → ℕ
  | 6 => 750
  | 8 => 850
  | _ => 0

def lowEvenSphereNum : ℕ → ℝ
  | 6 => 4096/945
  | 8 => 65536/15015
  | _ => 0

def lowEvenBallNum : ℕ → ℝ
  | 6 => 131072/35035
  | 8 => 134217728/34459425
  | _ => 0
def lowEvenCutoff (d : ℕ) : ℝ := (lowEvenCutoffNumerator d : ℝ)/1000

def lowEvenSphereUpper (d : ℕ) : ℝ := lowEvenSphereNum d / (314159/100000)

def lowEvenBallLower (d : ℕ) : ℝ := lowEvenBallNum d / (314160/100000)

def lowEvenBallVarUpper (d : ℕ) : ℝ :=
  2*((d:ℝ)/((d:ℝ)+2)) - (lowEvenBallLower d)^2

private theorem sphereGammaMean_low_eq_4 : sphereGammaMean 4 = (64:ℝ)/15/Real.pi := by
  rw [sphereGammaMean_step 2 (by decide),sphereGammaMean_two]
  ring

private theorem ballGammaMean_low_eq_4 : Steinerberger28.gammaMean 4 = (16384:ℝ)/4725/Real.pi := by
  rw [Steinerberger28.gammaMean_step 2 (by decide),Steinerberger28.gammaMean_two]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_low_eq_6 : sphereGammaMean 6 = (4096:ℝ)/945/Real.pi := by
  rw [sphereGammaMean_step 4 (by decide),sphereGammaMean_low_eq_4]
  ring

private theorem ballGammaMean_low_eq_6 : Steinerberger28.gammaMean 6 = (131072:ℝ)/35035/Real.pi := by
  rw [Steinerberger28.gammaMean_step 4 (by decide),ballGammaMean_low_eq_4]
  norm_num [Steinerberger28.meanRatio]
  ring

private theorem sphereGammaMean_low_eq_8 : sphereGammaMean 8 = (65536:ℝ)/15015/Real.pi := by
  rw [sphereGammaMean_step 6 (by decide),sphereGammaMean_low_eq_6]
  ring

private theorem ballGammaMean_low_eq_8 : Steinerberger28.gammaMean 8 = (134217728:ℝ)/34459425/Real.pi := by
  rw [Steinerberger28.gammaMean_step 6 (by decide),ballGammaMean_low_eq_6]
  norm_num [Steinerberger28.meanRatio]
  ring

theorem lowEven_gamma_exact {k : ℕ} (hlo : 3 ≤ k) (hhi : k ≤ 4) :
    sphereGammaMean (2*k) = lowEvenSphereNum (2*k)/Real.pi ∧
    Steinerberger28.gammaMean (2*k) = lowEvenBallNum (2*k)/Real.pi := by
  interval_cases k <;> constructor
  · exact sphereGammaMean_low_eq_6
  · exact ballGammaMean_low_eq_6
  · exact sphereGammaMean_low_eq_8
  · exact ballGammaMean_low_eq_8

theorem lowEven_cutoff_certificate {k : ℕ} (hlo : 3 ≤ k) (hhi : k ≤ 4) :
    let d := 2*k
    let c := lowEvenCutoff d
    let V := lowEvenBallVarUpper d
    let A := 2-(lowEvenSphereUpper d)^2
    0 < c ∧ c < 1 ∧ 0 < lowEvenSphereNum d ∧ 0 < lowEvenBallNum d ∧
      0 < A ∧ 0 < V ∧
        V^k*(1-c^d)^(k+1) < (A*((d:ℝ)/((d:ℝ)+2))*(1-c^(d+2)))^k := by
  dsimp only
  interval_cases k <;>
    norm_num [lowEvenCutoff,lowEvenCutoffNumerator,lowEvenSphereUpper,
      lowEvenSphereNum,lowEvenBallVarUpper,lowEvenBallLower,lowEvenBallNum]

#print axioms lowEven_gamma_exact
#print axioms lowEven_cutoff_certificate
end VarianceMiddleEvenCut

namespace VarianceMiddleEvenCut
open VarianceCut VarianceRadialSeries

theorem even_low_actual_shell_above_ball_space {n d k : ℕ}
    (hdn : n+1=d) (hdk : d=2*k)
    (hlo : 3 ≤ k) (hhi : k ≤ 4) {u : ℝ} (hu : 0 ≤ u)
    (ht : lowEvenCutoff d ≤ normalizedRatio d u) :
    pairDistanceVariance (volumeShellMeasure (Space n) 0 1) <
      pairDistanceVariance (volumeShellMeasure (Space n) u (u+1)) := by
  let c := lowEvenCutoff d
  let C := lowEvenSphereUpper d
  let V := lowEvenBallVarUpper d
  let A := 2-C^2
  let Q := 1-c^d
  let S := ((d:ℝ)/((d:ℝ)+2))*(1-c^(d+2))
  have hd : 0<d := by omega
  have hdE : Module.finrank ℝ (Space n) = d := (finrank_space n).trans hdn
  have hcert := lowEven_cutoff_certificate hlo hhi
  rw [← hdk] at hcert
  obtain ⟨hc,hc₁,hCN,hBN,hA,hVp,hCompare⟩ := hcert
  have hπlo : (314159/100000:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hπhi : Real.pi ≤ (314160/100000:ℝ) := by linarith [Real.pi_lt_d4]
  obtain ⟨hG,hB⟩ := lowEven_gamma_exact hlo hhi
  rw [← hdk] at hG hB
  have hCbound : sphereGammaMean (n+1) ≤ C := by
    rw [hdn,hG]
    exact div_le_div_of_nonneg_left hCN.le (by norm_num) hπlo
  have hBbound : lowEvenBallLower d ≤ Steinerberger28.gammaMean d := by
    rw [hB]
    exact div_le_div_of_nonneg_left hBN.le Real.pi_pos hπhi
  have hBl₀ : 0 ≤ lowEvenBallLower d := by unfold lowEvenBallLower; positivity
  have hbSq := pow_le_pow_left₀ hBl₀ hBbound 2
  have hVupper : pairDistanceVariance (volumeShellMeasure (Space n) 0 1) ≤ V := by
    rw [shellVariance_ball_eq (by omega : 2 ≤ d) hdE]
    exact sub_le_sub_left hbSq _
  have hQ : 0 < Q := sub_pos.mpr (by simpa using pow_lt_pow_left₀ hc₁ hc.le hd.ne')
  have hU₀ : 0 ≤ cutoffVolume d c := div_nonneg (pow_nonneg hc.le _) hQ.le
  have hU_le := cutoffVolume_le hd hc.le hc₁ hu ht
  have hQcut := shellSecond_pos hd hdE hU₀
  have hQmon := shellSecond_mono hd hdE hU₀ hU_le
  have hPow : (shellSecond (Space n) (cutoffVolume d c))^k * Q^(k+1) = S^k := by
    exact shellSecond_cut_pow hd hdk hdE hc.le hc₁
  have hPowLt : V^k * Q^(k+1) <
      (A * shellSecond (Space n) (cutoffVolume d c))^k * Q^(k+1) := by
    rw [mul_pow,mul_assoc,hPow,← mul_pow]
    simpa only [A,S,← mul_assoc] using hCompare
  have hLess : V < A * shellSecond (Space n) (cutoffVolume d c) := by
    by_contra hn
    have hle := pow_le_pow_left₀ (mul_nonneg hA.le hQcut.le) (le_of_not_gt hn) k
    exact (not_le_of_gt hPowLt) (mul_le_mul_of_nonneg_right hle (pow_nonneg hQ.le _))
  have hμ := volumeShellMeasure_one_centered (Space n) hu
  have hBound : A * shellSecond (Space n) u ≤
      pairDistanceVariance (volumeShellMeasure (Space n) u (u+1)) :=
    pairVariance_lower (by omega : 3 ≤ n) _ _ hμ (shellSecond (Space n) u)
      (hQcut.trans_le hQmon) rfl C hCbound
  exact (hVupper.trans_lt hLess).trans_le ((mul_le_mul_of_nonneg_left hQmon hA.le).trans hBound)

/-- Above the exact published cutoff, an actual mass-one shell is strictly worse
than the ball. Covers all even dimensions 6 and 8, including those whose
low-ratio stationary equation is certified separately. -/
theorem even_low_actual_shell_above_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {d : ℕ} (hdE : Module.finrank ℝ E = d) (hde : Even d)
    (hlo : 6 ≤ d) (hhi : d ≤ 8) {u : ℝ} (hu : 0 ≤ u)
    (ht : (lowEvenCutoffNumerator d : ℝ)/1000 ≤ normalizedRatio d u) :
    pairDistanceVariance (volumeShellMeasure E 0 1) <
      pairDistanceVariance (volumeShellMeasure E u (u+1)) := by
  obtain ⟨k,hk⟩ := hde
  let n := d-1
  have hdn : n+1=d := by dsimp [n]; omega
  let L := VarianceShellSeries.ambientShapeEquiv n (hdE.trans hdn.symm)
  have hi (v : ℝ) (hv : 0 ≤ v) :
      pairDistanceVariance (volumeShellMeasure (Space n) v (v+1)) =
        pairDistanceVariance (volumeShellMeasure E v (v+1)) := by
    let _ := (volumeShellMeasure_one_centered E hv).probability
    rw [← VarianceShellSeries.volumeShellMeasure_map_isometry L v (v+1)]
    exact VarianceShellSeries.pairDistanceVariance_map_isometry L _
  have h := even_low_actual_shell_above_ball_space hdn
    (by omega : d=2*k) (by omega : 3≤k) (by omega : k≤4) hu ht
  rw [hi u hu,show (1:ℝ)=0+1 by norm_num,hi 0 le_rfl] at h
  simpa only [zero_add] using h

#print axioms even_low_actual_shell_above_ball_space
#print axioms even_low_actual_shell_above_ball
end VarianceMiddleEvenCut
