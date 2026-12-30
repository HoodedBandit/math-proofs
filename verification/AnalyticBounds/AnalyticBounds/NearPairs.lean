import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Passing from exact to approximate coincidences of differences
in Lemma 4 of the smooth-number paper. Keep every multiplicity. -/
namespace SmoothSpacing
open Finset

theorem interval_packing {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b δ : ℝ} (hd : 0 < δ) (hab : a ≤ b)
    (hb : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i-x j|) :
    (s.card:ℝ) ≤ 1 + (b-a)/δ := by
  let f := fun i => ⌊(x i-a)/δ⌋₊
  have h₁ (i : ι) (hi : i ∈ s) : (f i:ℝ) ≤ (x i-a)/δ :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr (hb i hi).1) hd.le)
  have h₂ (i : ι) : (x i-a)/δ < (f i:ℝ)+1 := Nat.lt_floor_add_one _
  have hsub : s.image f ⊆ range (⌊(b-a)/δ⌋₊+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (hb i hi).2 _) hd.le)))
  have hi : Set.InjOn f (↑s) := by
    intro i hi j hj he
    by_contra hn
    have ha := (le_div_iff₀ hd).mp (h₁ i hi)
    have hb' := (le_div_iff₀ hd).mp (h₁ j hj)
    have hc := (div_lt_iff₀ hd).mp (h₂ i)
    have hd' := (div_lt_iff₀ hd).mp (h₂ j)
    rw [he] at ha hc
    exact not_lt.mpr (hs i hi j hj hn) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hx := card_le_card hsub
  rw [card_image_of_injOn hi,card_range] at hx
  have hc : (s.card:ℝ) ≤ (⌊(b-a)/δ⌋₊:ℝ)+1 := by exact_mod_cast hx
  linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hd.le)]

noncomputable def closeWeight {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (r : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, if |x i-x j| ≤ r then w i*w j else 0

theorem weighted_pairs {ι : Type*} (s : Finset ι) (x w : ι → ℝ)
    {δ r : ℝ} (hd : 0 < δ) (hr : 0 ≤ r)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i-x j|) :
    closeWeight s x w r ≤ (1+2*r/δ) * ∑ i ∈ s, (w i)^2 := by
  let A := fun i j => if |x i-x j| ≤ r then (w i)^2 else 0
  have h₁ : ∑ i ∈ s, ∑ j ∈ s, A i j ≤ (1+2*r/δ) * ∑ i ∈ s, (w i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    let t := s.filter (fun j => |x i-x j| ≤ r)
    have hb : ∀ j ∈ t, x i-r ≤ x j ∧ x j ≤ x i+r := by
      intro j hj
      obtain ⟨h,h'⟩ := abs_le.mp (mem_filter.mp hj).2
      constructor <;> linarith
    have hp := interval_packing t x hd (by linarith) hb
      (fun k hk j hj => hs k (mem_filter.mp hk).1 j (mem_filter.mp hj).1)
    rw [show x i+r-(x i-r) = 2*r by ring] at hp
    unfold A
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have h₂ : 2*closeWeight s x w r ≤ ∑ i ∈ s, ∑ j ∈ s, (A i j + A j i) := by
    rw [closeWeight,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    unfold A
    rw [abs_sub_comm (x j) (x i)]
    split
    · linarith [sq_nonneg (w i-w j)]
    · simp
  simp only [sum_add_distrib] at h₂
  have he : ∑ i ∈ s, ∑ j ∈ s, A j i = ∑ i ∈ s, ∑ j ∈ s, A i j := sum_comm
  linarith only [h₁,h₂,he]

end SmoothSpacing
