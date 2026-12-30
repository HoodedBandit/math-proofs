import AnalyticBounds.NearPairs

/-! Spacing on clearing four denominators. The common sizes J and N
are real, the frequencies and denominators are integral. -/
namespace SmoothSpacing
open Finset

def IsDifference (J N y : ℝ) : Prop :=
  ∃ j k : ℤ, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m:ℝ) ≤ 2*N ∧ (n:ℝ) ≤ 2*N ∧
    y = N*(j:ℝ)/(J*m) - N*(k:ℝ)/(J*n)

theorem clear_pair {J N y : ℝ} (hj : 0 < J) (h : IsDifference J N y) :
    ∃ a b : ℤ, 0 < (b:ℝ) ∧ (b:ℝ) ≤ 4*N^2 ∧ y = N/J*((a:ℝ)/b) := by
  obtain ⟨j,k,m,n,hm,hn,hm',hn',rfl⟩ := h
  refine ⟨j*n-k*m,m*n,?_,?_,?_⟩
  · push_cast
    positivity
  · push_cast
    have h₁ := mul_le_mul hm' hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hm')
    linarith
  · push_cast
    field_simp
    ring

theorem distinct_gap {J N y z : ℝ} (hj : 0 < J) (hn : 0 < N)
    (hy : IsDifference J N y) (hz : IsDifference J N z) (hne : y ≠ z) :
    1 / (16*J*N^3) ≤ |y-z| := by
  obtain ⟨a,b,hb,hb',rfl⟩ := clear_pair hj hy
  obtain ⟨c,d,hd,hd',rfl⟩ := clear_pair hj hz
  have he : a*d ≠ b*c := by
    intro he
    apply hne
    congr 1
    rw [div_eq_div_iff hb.ne' hd.ne',mul_comm (c:ℝ)]
    exact_mod_cast he
  have hdet : (1:ℝ) ≤ |(a:ℝ)*d-(b:ℝ)*c| := by
    have hl : (1:ℤ) ≤ |a*d-b*c| := by
      have ht := abs_pos.mpr (sub_ne_zero.mpr he)
      omega
    exact_mod_cast hl
  rw [← mul_sub,div_sub_div _ _ hb.ne' hd.ne',abs_mul,abs_of_pos (div_pos hn hj),abs_div,
    abs_of_pos (mul_pos hb hd)]
  have hp : (b:ℝ)*d ≤ 16*N^4 :=
    (mul_le_mul hb' hd' hd.le (by positivity)).trans (le_of_eq (by ring))
  have hlo := div_le_div₀ (abs_nonneg _) hdet (mul_pos hb hd) hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo (div_pos hn hj).le)
  field_simp
  ring

theorem approximate_differences {ι : Type*} (s : Finset ι) (y w : ι → ℝ)
    {J N r : ℝ} (hj : 0 < J) (hn : 0 < N) (hr : 0 ≤ r)
    (hy : ∀ i ∈ s, IsDifference J N (y i)) (hi : Set.InjOn y (↑s)) :
    closeWeight s y w r ≤ (1 + 32*r*J*N^3) * ∑ i ∈ s, (w i)^2 := by
  have h := weighted_pairs s y w (δ:=1/(16*J*N^3)) (by positivity) hr
    (fun i h₁ j h₂ he => distinct_gap hj hn (hy i h₁) (hy j h₂)
      (fun e => he (hi h₁ h₂ e)))
  rw [one_div,div_inv_eq_mul] at h
  exact h.trans (le_of_eq (by ring))

end SmoothSpacing
