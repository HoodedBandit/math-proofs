import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Harmonic quadrature for §§9 and 17 of the even smooth numbers paper.
The variable in each cell is measured in millionths. Rescaling both
endpoints leaves the integral of 1/x unchanged. -/

namespace SmoothQuadrature
open Finset Real MeasureTheory

noncomputable def harmonic (a b : ℝ) : ℝ := ∫ x in a..b, 1 / x

theorem harmonic_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    harmonic a b = log (b / a) :=
  integral_one_div_of_pos ha hb

theorem rescale {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    harmonic (a / s) (b / s) = harmonic a b := by
  rw [harmonic_log (by positivity) (by positivity), harmonic_log ha hb,
    div_div_div_cancel_right₀ hs.ne']

noncomputable def oddSum (t : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)

/-- The error after any number of odd terms is bounded by a geometric tail. -/
theorem odd_error {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    0 ≤ log (1+t) - log (1-t) - oddSum t n ∧
    log (1+t) - log (1-t) - oddSum t n ≤ 2 * t^(2*n+1) * (1-t^2)⁻¹ := by
  have h := (hasSum_nat_add_iff' n).mpr
    (hasSum_log_sub_log_of_abs_lt_one (show |t| < 1 by rwa [abs_of_nonneg ht]))
  refine ⟨h.nonneg (fun k => by positivity), ?_⟩
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t)
    (show t^2 < 1 by nlinarith)).mul_left (2 * t^(2*n+1))
  refine hasSum_le (fun k => ?_) h hg
  dsimp
  rw [show 2 * (k + n) + 1 = 2*n+1 + 2*k by omega, pow_add, pow_mul]
  calc
    _ ≤ 2 * 1 * (t^(2*n+1) * (t^2)^k) := by
      gcongr
      exact div_le_self zero_le_one (by simp; positivity)
    _ = _ := by ring

theorem ratio_error {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    let t := (b-a)/(b+a)
    0 ≤ harmonic a b - oddSum t n ∧
    harmonic a b - oddSum t n ≤ 2 * t^(2*n+1) * (1-t^2)⁻¹ := by
  let t := (b-a)/(b+a)
  have hb := ha.trans_le hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < b+a)).mpr (by linarith)
  have he : harmonic a b = log (1+t) - log (1-t) := by
    rw [harmonic_log ha hb, ← log_div (by positivity) (by linarith)]
    congr 1
    unfold t
    field_simp
    ring
  rw [he]
  exact odd_error ht ht' n

/-- The midpoint and trapezoid enclosures hold on any positive interval. -/
theorem harmonic_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2*(b-a)/(a+b) ≤ harmonic a b ∧
    harmonic a b ≤ (b-a)*(a+b)/(2*a*b) := by
  have hb := ha.trans_le hab
  constructor
  · have h := (ratio_error ha hab 1).1
    simp [oddSum] at h
    rw [add_comm a b, mul_div_assoc]
    linarith
  · have h := (ratio_error ha hab 0).2
    simp [oddSum] at h
    refine le_trans h ?_
    have he : 1 - ((b-a)/(b+a))^2 = 4*a*b/(b+a)^2 := by
      field_simp
      ring
    rw [he]
    apply le_of_eq
    field_simp
    ring


/-- The harmonic mass of the paper's prime list, bounded to the precision used by the certificate. -/
noncomputable def primeMass := harmonic (0.125700 : ℝ) 0.148827

theorem prime_mass_interval :
    168886441955336 / 10^15 ≤ primeMass ∧ primeMass ≤ 168886441958004 / 10^15 := by
  have h := ratio_error (a := 0.125700) (b := 0.148827) (by norm_num) (by norm_num) 6
  unfold primeMass
  norm_num [oddSum, Finset.sum_range_succ] at h
  constructor <;> linarith

theorem prime_mass_upper : primeMass ≤ 168886442 / 10^9 := by
  linarith [prime_mass_interval.2]

/-- The prime component of (7), including its multiplicity of two. -/
noncomputable def primeGain : ℝ :=
  2 * ∫ u in (0.125700 : ℝ)..0.148827, (u - 0.101836) / u

theorem prime_gain_identity :
    primeGain = 2 * (0.023127 - 0.101836 * primeMass) := by
  have hi : IntervalIntegrable (fun u : ℝ => 1 / u) volume 0.125700 0.148827 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0.125700 : ℝ) ≤ 0.148827)] at hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1)
  unfold primeGain primeMass harmonic
  rw [intervalIntegral.integral_congr (g := fun u => 1 - 0.101836 * (1/u)) ?_,
    intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  · ring
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0.125700 : ℝ) ≤ 0.148827)] at hx
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  field_simp


theorem prime_gain_lower : 11856560 / 10^9 ≤ primeGain := by
  rw [prime_gain_identity]
  linarith [prime_mass_interval.2]

end SmoothQuadrature
