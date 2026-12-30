import AnalyticBounds.Primitive

/-! Endpoint evaluations for the two halves of the semiprime integral.
All error terms are bounded in Lean using the geometric tail. -/
namespace SmoothQuadrature
open Real
set_option maxHeartbeats 1800000

theorem log_two_cert :
    69314718055 / 10^11 ≤ log ((2:ℝ)/1) ∧ log ((2:ℝ)/1) ≤ 69314718056 / 10^11 := by
  have h := ratio_error (a := 1) (b := 2) (by norm_num) (by norm_num) 15
  rw [harmonic_log (by norm_num) (by norm_num)] at h
  norm_num [oddSum, Finset.sum_range_succ] at h ⊢
  constructor <;> linarith

theorem log_low_cert :
    26342139781 / 10^11 ≤ log ((124932:ℝ)/96000) ∧ log ((124932:ℝ)/96000) ≤ 26342139782 / 10^11 := by
  have h := ratio_error (a := 96000) (b := 124932) (by norm_num) (by norm_num) 8
  rw [harmonic_log (by norm_num) (by norm_num)] at h
  norm_num [oddSum, Finset.sum_range_succ] at h ⊢
  constructor <;> linarith

theorem log_mid_cert :
    26954992412 / 10^11 ≤ log ((125700:ℝ)/96000) ∧ log ((125700:ℝ)/96000) ≤ 26954992413 / 10^11 := by
  have h := ratio_error (a := 96000) (b := 125700) (by norm_num) (by norm_num) 8
  rw [harmonic_log (by norm_num) (by norm_num)] at h
  norm_num [oddSum, Finset.sum_range_succ] at h ⊢
  constructor <;> linarith

theorem log_high_cert :
    30660298833 / 10^11 ≤ log ((125700:ℝ)/92508) ∧ log ((125700:ℝ)/92508) ≤ 30660298834 / 10^11 := by
  have h := ratio_error (a := 92508) (b := 125700) (by norm_num) (by norm_num) 8
  rw [harmonic_log (by norm_num) (by norm_num)] at h
  norm_num [oddSum, Finset.sum_range_succ] at h ⊢
  constructor <;> linarith

noncomputable def weightedMass :=
  antideriv 12000 137700 - antideriv 12000 136932 -
  (antideriv 125700 148827 - antideriv 125700 137700)

theorem weighted_bound :
    167720703 / 10^9 ≤ weightedMass ∧ weightedMass ≤ 167720705 / 10^9 := by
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
  norm_num [weightedMass, antideriv, term, cubic] at *
  constructor <;> linarith
end SmoothQuadrature
