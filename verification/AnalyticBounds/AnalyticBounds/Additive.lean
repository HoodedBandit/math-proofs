import AnalyticBounds.Fourier

/-! An additive large sieve on a period. All constants are explicit.
Right-hand arcs of length 1/Q² fit for proper fractions of denominator
at most Q, including zero if it is present. -/
namespace PrimeBounds
open MeasureTheory intervalIntegral Finset
open scoped InnerProductSpace

theorem derivative_energy (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ}
    (hm : ∀ n ∈ s, |(n:ℝ)| ≤ M) :
    energy s (dc c) ≤ (2*Real.pi*M)^2 * energy s c := by
  unfold energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  have hf : ‖freq n‖ ≤ 2*Real.pi*M := by
    unfold freq
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm n hn) (by positivity)
  rw [dc,norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hf 2) (sq_nonneg _)

theorem variation_point (u v : ℂ) {A : ℝ} (ha : 0 < A) :
    |2 * ⟪u,v⟫_ℝ| ≤ A * ‖u‖^2 + ‖v‖^2 / A := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ ha]
  linarith only [sq_nonneg (A * ‖u‖ - ‖v‖)]

theorem total_variation (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ} (hp : 0 < M)
    (hm : ∀ n ∈ s, |(n:ℝ)| ≤ M) :
    (∫ t in (0:ℝ)..1, |2 * ⟪trig s c t,trig s (dc c) t⟫_ℝ|) ≤
      4*Real.pi*M * energy s c := by
  let A := 2*Real.pi*M
  have ha : 0 < A := by unfold A; positivity
  have h1 := ((trig_cont s c).norm.pow 2).intervalIntegrable 0 1 (μ:=volume)
  have h2 := ((trig_cont s (dc c)).norm.pow 2).intervalIntegrable 0 1 (μ:=volume)
  have hh : Continuous (fun t => |2 * ⟪trig s c t,trig s (dc c) t⟫_ℝ|) :=
    (continuous_const.mul ((trig_cont s c).inner (trig_cont s (dc c)))).abs
  have he := integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (hh.intervalIntegrable _ _ (μ:=volume)) ((h1.const_mul A).add (h2.div_const A))
    (fun t _ => variation_point _ _ ha)
  rw [intervalIntegral.integral_add (h1.const_mul A) (h2.div_const A),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,parseval,parseval] at he
  have hb : energy s (dc c) / A ≤ A * energy s c := by
    rw [div_le_iff₀ ha]
    exact (derivative_energy s c hm).trans (le_of_eq (by unfold A; ring))
  unfold A at *
  linarith only [he,hb]

theorem additive_sieve {ι : Type*} (u : Finset ι) (x : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hx : ∀ i ∈ u, 0 ≤ x i ∧ x i + δ ≤ 1)
    (hs : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → δ ≤ |x i - x j|)
    (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ} (hp : 0 < M) (hm : ∀ n ∈ s, |(n:ℝ)| ≤ M) :
    ∑ i ∈ u, ‖trig s c (x i)‖^2 ≤ (1/δ + 4*Real.pi*M) * energy s c := by
  have h := separated_sampling u x hδ (by norm_num) hx hs ((trig_cont s c).norm.pow 2)
    (fun t => sq_nonneg _) (continuous_const.mul
    ((trig_cont s c).inner (trig_cont s (dc c)))) (fun t => (trig_deriv s c t).norm_sq)
  rw [parseval] at h
  refine (h.trans (add_le_add le_rfl (total_variation s c hp hm))).trans (le_of_eq ?_)
  ring

end PrimeBounds
