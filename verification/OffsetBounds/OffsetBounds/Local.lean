import OffsetBounds.Offsets

namespace OffsetBounds
open Finset
set_option maxHeartbeats 1800000

/-- Cauchy with pointwise inequalities, using natural numbers only. -/
theorem discrete_cs {ι : Type*} (S : Finset ι) (x a b : ι → ℕ)
    (h : ∀ i ∈ S, (x i)^2 ≤ a i * b i) :
    (∑ i ∈ S, x i)^2 ≤ (∑ i ∈ S, a i) * ∑ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hu := h i (mem_insert_self i s)
    have hv := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    have hx : 2*x i*(∑ j ∈ s, x j) ≤ a i * (∑ j ∈ s, b j) + b i * (∑ j ∈ s, a j) := by
      have he := Nat.mul_le_mul hu hv
      have heg : (2*x i*(∑ j ∈ s, x j))^2 ≤
          (a i * (∑ j ∈ s, b j) + b i * (∑ j ∈ s, a j))^2 := by
        have hab : ∀ a b : ℕ, 4*a*b ≤ (a+b)^2 := by
          intro a b
          zify
          nlinarith [sq_nonneg ((a : ℤ) - b)]
        nlinarith only [he,hab (a i * (∑ j ∈ s, b j)) (b i * (∑ j ∈ s, a j))]
      exact le_of_not_gt fun hc => (not_le_of_gt (Nat.pow_lt_pow_left hc (by decide : 2 ≠ 0))) heg
    nlinarith only [hu,hv,hx]

def mass (P L : Finset Pair) : ℕ := ∑ l ∈ L, width P l * (width P l - 1)
def cost (P L : Finset Pair) : ℕ := ∑ p ∈ P, ∑ l ∈ L, (gap p l).natAbs.divisors.card

theorem path_total (P L : Finset Pair) :
    ∑ p ∈ P, loadAt P L p * (degree L p-1) ≤ 2 * cost P L := by
  calc
    _ ≤ ∑ z ∈ P ×ˢ L, ((P ×ˢ L).filter (fun t => through t.1 t.2 z.1 z.2)).card := by
      rw [sum_product]
      apply sum_le_sum
      intro p hp
      rw [loadAt,sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (filter_subset (hits p) L) (fun _ _ _ => Nat.zero_le _))
      apply sum_le_sum
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      exact le_of_eq (endpoints hp hm he).symm
    _ = ∑ z ∈ P ×ˢ L, ((P ×ˢ L).filter (fun t => through z.1 z.2 t.1 t.2)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ _ := by
      rw [sum_product,cost,mul_sum]
      apply sum_le_sum
      intro p _
      rw [mul_sum]
      exact sum_le_sum fun l _ => path_count P L p l

/-- r can vary from point to point. No condition at isolated points. -/
theorem local_energy (P L : Finset Pair) (r : Pair → ℕ)
    (hr : ∀ p ∈ P, ∀ l ∈ L, hits p l → width P l - 1 ≤ r p) :
    (mass P L)^2 ≤ (∑ p ∈ P, r p) * (mass P L + 2 * cost P L) := by
  have h : ∀ p ∈ P, loadAt P L p ≤ degree L p * r p := by
    intro p hp
    unfold degree loadAt
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun l hl => hr p hp l (mem_filter.mp hl).1 (mem_filter.mp hl).2
  unfold mass
  rw [← total_load]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (path_total P L) _))
  rw [← sum_add_distrib]
  apply discrete_cs
  intro p hp
  have hd : degree L p ≤ 1 + (degree L p - 1) := by omega
  have hl := (h p hp).trans (Nat.mul_le_mul_right (r p) hd)
  nlinarith only [Nat.mul_le_mul_right (loadAt P L p) hl]

end OffsetBounds
