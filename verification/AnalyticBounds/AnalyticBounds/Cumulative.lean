import AnalyticBounds.Semiprimes

/-! A primitive bounding the cumulative mass of two small prime factors.
It uses a finite log expansion with an explicit remainder on 0 ≤ t ≤ 1/2. -/
namespace SmoothQuadrature
open Real Finset MeasureTheory intervalIntegral

noncomputable def truncLog (t : ℝ) :=
  (∑ i ∈ range 8, t ^ (i+1) / ((i:ℝ)+1)) + 2*t^9

theorem trunc_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    -truncLog t ≤ log (1-t) := by
  have h := abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht]; linarith) 8
  rw [abs_of_nonneg ht] at h
  have he : t ^ (8+1) / (1-t) ≤ 2*t^9 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-t)]
    change t^9 ≤ 2*t^9*(1-t)
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1-t) by linarith) (pow_nonneg ht 9)]
  unfold truncLog
  linarith [(abs_le.mp h).1]

noncomputable def lowerPrimitive (v : ℝ) :=
  log (v/12000)^2 / 2 +
    (∑ i ∈ range 8, (12000/v)^(i+1) / ((i:ℝ)+1)^2) +
    2 * (12000/v)^9 / 9

noncomputable def lowerDensity (v : ℝ) :=
  (log (v/12000) - truncLog (12000/v)) / v

theorem power_deriv {v : ℝ} (hv : 0 < v) (i : ℕ) :
    HasDerivAt (fun u => (12000/u)^(i+1) / ((i:ℝ)+1)^2)
      (-((12000/v)^(i+1)/((i:ℝ)+1)) / v) v := by
  have h := ((hasDerivAt_const v (12000:ℝ)).div (hasDerivAt_id' v) hv.ne').pow (i+1)
  convert h.div_const (((i:ℝ)+1)^2) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
  field_simp
  ring

theorem lower_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt lowerPrimitive (lowerDensity v) v := by
  have ht := (hasDerivAt_const v (12000:ℝ)).div (hasDerivAt_id' v) hv.ne'
  have hl := ((hasDerivAt_id' v).div_const 12000).log (by positivity)
  have hs := HasDerivAt.sum (u := range 8) (fun i _ => power_deriv hv i)
  have h := (((hl.pow 2).div_const 2).add hs).add (((ht.pow 9).const_mul 2).div_const 9)
  convert h using 1
  unfold lowerDensity truncLog
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

theorem lower_comparison {v : ℝ} (hv : 24000 ≤ v) (hu : v ≤ 133132) :
    lowerDensity v ≤ sigma v := by
  have hv' : 0 < v := by linarith
  have ht : 12000/v ≤ 1/2 := (div_le_iff₀ hv').mpr (by linarith)
  have he : log ((v-12000)/12000) = log (v/12000) + log (1-12000/v) := by
    rw [← Real.log_mul (by positivity) (by linarith)]
    congr 1
    field_simp
    ring
  rw [sigma_formula hv (by linarith)]
  unfold left right lowerDensity
  rw [max_eq_left (by linarith), min_eq_right (by linarith),
    harmonic_log (by norm_num) (by linarith), he]
  exact div_le_div_of_nonneg_right (by linarith [trunc_lower (by positivity) ht]) hv'.le


theorem log_endpoint_lower {x : ℝ} (hx : 96000 ≤ x) :
    3 * log 2 + oddSum ((x-96000)/(x+96000)) 4 ≤ log (x/12000) := by
  have h := (ratio_error (by norm_num : (0:ℝ) < 96000) hx 4).1
  rw [harmonic_log (by norm_num) (by linarith)] at h
  have he : log (x/12000) = log (2^3) + log (x/96000) := by
    have hx' : 0 < x := by linarith
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  rw [he, log_pow]
  push_cast
  linarith

theorem cumulative_value :
    2.1648 ≤ lowerPrimitive 133132 - lowerPrimitive 24000 := by
  have hu := log_endpoint_lower (x:=133132) (by norm_num)
  have h2 := log_two_cert
  norm_num [oddSum, Finset.sum_range_succ] at hu h2
  have hh : 2.40643 ≤ log (133132/12000) := by norm_num; linarith
  have hhi : log 2 ^ 2 ≤ (0.693148:ℝ)^2 := by nlinarith
  have hlo := pow_le_pow_left₀ (by norm_num) hh 2
  norm_num [lowerPrimitive, Finset.sum_range_succ] at hlo ⊢
  linarith

theorem cumulative_lower : 2.1648 ≤ ∫ v in (24000:ℝ)..133132, sigma v := by
  have hab : (24000:ℝ) ≤ 133132 := by norm_num
  have hp (v : ℝ) (h : v ∈ Set.uIcc (24000:ℝ) 133132) : 0 < v := by
    rw [Set.uIcc_of_le hab] at h
    linarith [h.1]
  have hi : IntervalIntegrable lowerDensity volume 24000 133132 := by
    apply ContinuousOn.intervalIntegrable
    have hh : ContinuousOn (fun v : ℝ => 12000/v) (Set.uIcc (24000:ℝ) 133132) :=
      continuousOn_const.div continuousOn_id (fun v h => (hp v h).ne')
    have hl : ContinuousOn (fun v : ℝ => log (v/12000)) (Set.uIcc (24000:ℝ) 133132) :=
      (continuous_id.div_const _).continuousOn.log (fun v h => (div_pos (hp v h) (by norm_num)).ne')
    have ht : Continuous truncLog := by unfold truncLog; fun_prop
    exact (hl.sub (ht.comp_continuousOn hh)).div continuousOn_id (fun v h => (hp v h).ne')
  refine cumulative_value.trans ?_
  rw [← integral_eq_sub_of_hasDerivAt (fun v h => lower_deriv (hp v h)) hi]
  exact integral_mono_on hab hi (sigma_integrable le_rfl hab (by norm_num))
    fun v h => lower_comparison h.1 h.2

end SmoothQuadrature
