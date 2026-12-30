import PairSieve.Weighted

namespace PairSieve
open Finset
set_option maxHeartbeats 2200000

variable {I : Finset ℕ} {B : ℕ} {r : Row} {M : ℤ}

def exceptions (I : Finset ℕ) (s : ℕ → Site) := I.filter fun n => ¬ Shape (s n)
def charges (I : Finset ℕ) (B : ℕ) : ℤ := ∑ n ∈ I, ((large B n).card : ℤ)
def estimate (I : Finset ℕ) (B : ℕ) (s : ℕ → Site) (r : Row) (M : ℤ) :=
  (∑ n ∈ I, min M (score r (s n) (capacity (s n)))) - 6*r.c*charges I B

theorem convex_cap {N K A D M X : ℤ} (hd : 0 ≤ D) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (hx : X ≤ N*M) (hy : X ≤ N*D+K*(M-D)) :
    X-D*A ≤ M*max K (N-A) := by
  let U := max K (N-A)
  have h₁ : K ≤ U := le_max_left _ _
  have h₂ : N-A ≤ U := le_max_right _ _
  change X-D*A ≤ M*U
  rcases le_total M D with h | h
  · nlinarith only [hx,mul_le_mul_of_nonneg_right h ha,mul_le_mul_of_nonneg_left h₂ hm]
  · nlinarith only [hy,mul_le_mul_of_nonneg_left h₂ hd,
      mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]

variable (s : ℕ → Site) (Q R : ℕ → ℕ)

theorem cap_dominance (hr : r ∈ rows) (hm : 0 ≤ M)
    (hs : ∀ n ∈ I, Valid B (Q n) (R n) n (s n)) :
    estimate I B s r M ≤
      M * max ((exceptions I s).card : ℤ) ((I.card : ℤ) - charges I B) := by
  unfold estimate
  apply convex_cap (mul_nonneg (by decide) (signs hr).2) hm
  · exact sum_nonneg fun _ _ => by omega
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => min_le_left _ _
  · have he : ((exceptions I s).card : ℤ)*(M-6*r.c) =
        ∑ n ∈ I, if ¬Shape (s n) then M-6*r.c else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    rw [he,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    split
    · have hh := min_le_left M (score r (s n) (capacity (s n)))
      omega
    · rename_i h
      have hh := capped_point hr (hs n hn) (not_not.mp h) (e := 1) (Or.inr rfl)
      rw [one_mul,mul_one] at hh
      rw [add_zero]
      exact le_trans (min_le_right _ _) hh

theorem elementary (hq : ∀ n ∈ I, 0 < Q n ∧ Q n ≤ B)
    (hs : ∀ n ∈ I, Valid B (Q n) (R n) n (s n)) :
    max ((exceptions I s).card : ℤ) ((I.card : ℤ) - charges I B) ≤
      ((smooth I B).card : ℤ) := by
  apply max_le
  · apply Int.ofNat_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hn,hno⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨hn,eq_empty_iff_forall_not_mem.mpr ?_⟩
    intro p hp
    exact hno (limits_of_prime (hs n hn) (hq n hn).1 (hq n hn).2 hp)
  · have hc : (I.card : ℤ) = ∑ _n ∈ I, (1:ℤ) := by simp
    have he : ((smooth I B).card : ℤ) = ∑ n ∈ I, if large B n = ∅ then (1:ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hc,he,charges,← sum_sub_distrib]
    apply sum_le_sum
    intro n _
    split
    · omega
    · rename_i h
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega

theorem variable_sieve (hr : r ∈ rows) (hm : 0 ≤ M)
    (hq : ∀ n ∈ I, 0 < Q n ∧ Q n ≤ B)
    (hs : ∀ n ∈ I, Valid B (Q n) (R n) n (s n)) :
    estimate I B s r M ≤ M * ((smooth I B).card : ℤ) :=
  (cap_dominance s Q R hr hm hs).trans (mul_le_mul_of_nonneg_left (elementary s Q R hq hs) hm)

variable {α : Type*}

def flag (t : Trial) := ¬ Shape t.site ∨ (t.u = 0 ∧ 0 < t.w)
instance (t : Trial) : Decidable (flag t) := by unfold flag; infer_instance

def flagged (I : Finset ℕ) (T : ℕ → Finset α) (t : ℕ → α → Trial) :=
  I.filter fun n => ∃ a ∈ T n, flag (t n a)

theorem weighted_dominance (T : ℕ → Finset α) (t : ℕ → α → Trial)
    (hs : ∀ n ∈ I, ∀ a ∈ T n, Sound B n (t n a)) :
    total I T t M ≤ M * ((flagged I T t).card : ℤ) ∧ flagged I T t ⊆ smooth I B := by
  constructor
  · have he : M * ((flagged I T t).card : ℤ) =
        ∑ n ∈ I, if ∃ a ∈ T n, flag (t n a) then M else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    rw [he]
    apply sum_le_sum
    intro n hn
    split
    · exact min_le_left _ _
    · rename_i no
      apply le_trans (min_le_right _ _)
      apply sum_nonpos
      intro a ha
      have ht := hs n hn a ha
      have hf : ¬ flag (t n a) := fun h => no ⟨a,ha,h⟩
      have hshape : Shape (t n a).site := by
        by_contra h
        exact hf (Or.inl h)
      have hz : (t n a).u = 0 → (t n a).w ≤ 0 := by
        intro h
        exact le_of_not_gt fun h' => hf (Or.inr ⟨h,h'⟩)
      exact mul_nonpos_of_nonneg_of_nonpos ht.sign (sub_nonpos.mpr
        (capped_bound ht.row ht.valid hshape ht.cost ht.cap hz))
  · intro n hn
    obtain ⟨hn,a,ha,hf⟩ := mem_filter.mp hn
    have ht := hs n hn a ha
    refine mem_filter.mpr ⟨hn,eq_empty_iff_forall_not_mem.mpr ?_⟩
    intro p hp
    rcases hf with hf | ⟨hu,hw⟩
    · exact hf (limits_of_prime ht.valid ht.positive ht.range hp)
    · exact (not_le_of_gt hw) (ht.zero ⟨p,hp⟩ hu)

end PairSieve
