import AnalyticBounds.Semiprimes

/-! Equation (7), contributions of primes and semiprimes.
The factor of one million converts tick lengths to real exponents. -/

namespace SmoothQuadrature
open Real MeasureTheory intervalIntegral

noncomputable def momentValue :=
  term 0 12000 137700 - term 0 12000 136932 -
  (term 0 125700 148827 - term 0 125700 137700)

theorem moment_lower : 23892.4138 ≤ momentValue := by
  have h (a b : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) :
      log (a/b) = log (a/(b*2^n)) + (n:ℝ) * log 2 := by
    rw [← log_pow, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h1 := h 124932 12000 3 (by norm_num) (by norm_num)
  have h2 := h 125700 12000 3 (by norm_num) (by norm_num)
  have h3 := h 125700 23127 2 (by norm_num) (by norm_num)
  have h4 : log ((12000:ℝ)/125700) = - log ((125700:ℝ)/12000) := by
    rw [← log_inv, inv_div]
  have h5 : log ((23127:ℝ)/125700) = - log ((125700:ℝ)/23127) := by
    rw [← log_inv, inv_div]
  have hl := log_low_cert
  have hm := log_mid_cert
  have hh := log_high_cert
  have ht := log_two_cert
  norm_num [momentValue, term] at *
  linarith

theorem log_integral {a b c : ℝ} (hc : 0 < c) (ha : c < a) (hb : a ≤ b) :
    (∫ v in a..b, log ((v-c)/c)) = term 0 c b - term 0 c a := by
  have hv (v : ℝ) (h : v ∈ Set.uIcc a b) : c < v := by
    rw [Set.uIcc_of_le hb] at h
    exact ha.trans_le h.1
  apply integral_eq_sub_of_hasDerivAt
  · intro v h
    simpa only [pow_zero, one_mul] using term_deriv 0 hc (hv v h)
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.log
  · fun_prop
  · exact fun v h => (div_pos (sub_pos.mpr (hv v h)) hc).ne'

theorem moment_integrable {a b : ℝ} (ha : 24000 ≤ a) (hab : a ≤ b) (hb : b ≤ 148827) :
    IntervalIntegrable (fun v => v * sigma v) volume a b :=
  (sigma_integrable ha hab hb).continuousOn_mul continuousOn_id

theorem moment_eq :
    (∫ v in (136932:ℝ)..148827, v * sigma v) = momentValue := by
  have he {v : ℝ} (hv : 136932 ≤ v) (hu : v ≤ 148827) :
      v * sigma v = log (right v / left v) := by
    obtain ⟨hl,hle,_,_⟩ := endpoints (by linarith : 24000 ≤ v) hu
    have hp : 0 < v := by linarith
    rw [sigma_formula (by linarith) hu, harmonic_log hl (hl.trans_le hle)]
    field_simp
  have ha : (∫ v in (136932:ℝ)..137700, v * sigma v) =
      term 0 12000 137700 - term 0 12000 136932 := by
    rw [← log_integral (by norm_num) (by norm_num) (by norm_num)]
    apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by norm_num : (136932:ℝ) ≤ 137700)] at h
    dsimp only
    rw [he h.1 (by linarith [h.2])]
    unfold left right
    rw [min_eq_right (by linarith [h.2]),max_eq_left (by linarith [h.2])]
  have hb : (∫ v in (137700:ℝ)..148827, v * sigma v) =
      -(term 0 125700 148827 - term 0 125700 137700) := by
    rw [← log_integral (by norm_num) (by norm_num) (by norm_num),
      ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro v h
    rw [Set.uIcc_of_le (by norm_num : (137700:ℝ) ≤ 148827)] at h
    dsimp only
    rw [he (by linarith [h.1]) h.2]
    unfold left right
    rw [min_eq_left (by linarith [h.1]),max_eq_right (by linarith [h.1]),
      ← log_inv, inv_div]
  rw [← integral_add_adjacent_intervals (b := (137700:ℝ))
    (moment_integrable (by norm_num) (by norm_num) (by norm_num))
    (moment_integrable (by norm_num) (by norm_num) (by norm_num)), ha, hb]
  rfl


noncomputable def semiprimeGain : ℝ :=
  (∫ v in (136932:ℝ)..148827, (v - 101836) * sigma v) / 10^6

theorem gain_identity :
    semiprimeGain = (momentValue - 101836 * q₂) / 10^6 := by
  unfold semiprimeGain q₂
  have hb : (136932:ℝ) ≤ 148827 := by norm_num
  have h := sigma_integrable (by norm_num) hb (by norm_num)
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (moment_integrable (by norm_num) hb (by norm_num))
    (h.const_mul _), intervalIntegral.integral_const_mul, moment_eq]

theorem semiprime_gain_lower : 6812339 / 10^9 ≤ semiprimeGain := by
  rw [gain_identity]
  linarith [moment_lower,semiprime_bounds.2]

theorem combined_gain : 18668899 / 10^9 ≤ primeGain + semiprimeGain := by
  linarith [semiprime_gain_lower, prime_gain_lower]

end SmoothQuadrature
