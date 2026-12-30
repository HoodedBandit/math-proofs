import PrimeIntervals.Geometry

namespace Grimm.Weights
open Finset
variable {α β : Type*}

theorem tail (n B : ℝ) (hn : 0 ≤ n) (hb : 0 ≤ B) :
    (n - min n B) * B^3 ≤ n^4 := by
  rcases le_total n B with h|h
  · rw [min_eq_left h, sub_self, zero_mul]
    positivity
  · rw [min_eq_right h]
    calc
      _ ≤ n * B^3 := mul_le_mul_of_nonneg_right (sub_le_self n hb) (by positivity)
      _ ≤ n * n^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 3) hn
      _ = _ := by ring

/-- A finite four-moment estimate for the number of discarded terminal labels. -/
theorem deleted (Y : Finset α) (P : Finset β) (n : α → β → ℝ)
    (hn : ∀ y ∈ Y, ∀ p ∈ P, 0 ≤ n y p) {B : ℝ} (hB : 0 ≤ B) (D : ℝ) :
    let loss := fun p => ∑ y ∈ Y, (n y p - min (n y p) B)
    ((P.filter fun p => D < loss p).card : ℝ) * D * B^3 ≤
      ∑ y ∈ Y, ∑ p ∈ P, (n y p)^4 := by
  intro loss
  let F := P.filter fun p => D < loss p
  calc
    _ = (∑ _p ∈ F, D) * B^3 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (∑ p ∈ F, loss p) * B^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun p hp => (mem_filter.mp hp).2.le
    _ ≤ (∑ p ∈ P, loss p) * B^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p _ _
      exact sum_nonneg fun y _ => sub_nonneg.mpr (min_le_left _ _)
    _ ≤ _ := by
      simp only [loss, sum_mul]
      rw [sum_comm]
      exact sum_le_sum fun y hy => sum_le_sum fun p hp => tail _ _ (hn y hy p hp) hB

/-- For retained pairs, a lower bound on the test count times the normalized
weight. The scale s is the positive root mean square of the truncated counts. -/
theorem weighted_tests (I : Finset α) (n g tests : α → ℝ)
    {N mass s : ℝ} (hN : 0 ≤ N) (hs : 0 < s)
    (hg : ∀ i ∈ I, 0 ≤ g i ∧ g i ≤ n i)
    (ht : ∀ i ∈ I, N * n i ≤ tests i)
    (hrms : ∑ i ∈ I, (g i)^2 = mass * s^2) :
    (∑ i ∈ I, (g i / s)^2) = mass ∧
    N * mass * s ≤ ∑ i ∈ I, tests i * (g i / s) := by
  constructor
  · simp only [div_pow]
    simp only [div_eq_mul_inv, ← sum_mul, hrms]
    rw [← div_eq_mul_inv, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne')]
  · calc
      _ = (N * (∑ i ∈ I, (g i)^2)) / s := by
        rw [hrms, eq_div_iff hs.ne']
        ring
      _ = ∑ i ∈ I, (N * g i) * (g i / s) := by
        simp only [div_eq_mul_inv, mul_sum, sum_mul, sq, mul_assoc]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨h,h'⟩ := hg i hi
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h' hN).trans (ht i hi))
          (div_nonneg h hs.le)

end Grimm.Weights
