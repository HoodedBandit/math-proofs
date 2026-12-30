import PairSieve.Pairs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

namespace PairSieve
open Finset

/-- The two ranges and the divisors counted at a positive integer n.
No hypothesis is imposed on how the choices vary with n. -/
structure Site where
  single : Finset ℕ
  other : Finset ℕ
  pairs : Finset (Finset ℕ)
  avoid : Finset ℕ → Finset ℕ

structure Valid (B Q R n : ℕ) (s : Site) : Prop where
  pos : 0 < n
  size : n < B*Q^5
  joint : n < B*Q^4*R
  prime : ∀ p ∈ s.single, p.Prime ∧ p ∣ n ∧ Q ≤ p ∧ p ≤ B
  extra : ∀ d ∈ s.other, d ∣ n ∧ R ≤ d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p < Q
  marked : ∀ t ∈ s.pairs, t ⊆ s.other ∧ t.card = 2

def large (B n : ℕ) := n.primeFactors.filter (B < ·)
def smooth (I : Finset ℕ) (B : ℕ) := I.filter fun n => large B n = ∅

theorem smooth_iff {B n : ℕ} (hn : 0 < n) :
    large B n = ∅ ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B := by
  constructor
  · intro h p hp hd
    by_contra! hgt
    have hm : p ∈ large B n :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,hgt⟩
    rw [h] at hm
    exact not_mem_empty _ hm
  · intro h
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hlt⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact (not_lt_of_ge (h p hp hd)) hlt

variable {B Q R n p : ℕ} {s : Site}

theorem distinct_product (h : Valid B Q R n s) (hp : p ∈ large B n) :
    p * (∏ q ∈ s.single, q) ∣ n ∧ B * Q^s.single.card ≤ p * (∏ q ∈ s.single, q) := by
  obtain ⟨hp,hgt⟩ := mem_filter.mp hp
  have hn : p ∉ s.single := fun hm => (not_lt_of_ge (h.prime p hm).2.2.2) hgt
  have sub : insert p s.single ⊆ n.primeFactors := by
    intro q hq
    rcases mem_insert.mp hq with e | hm
    · exact e.symm ▸ hp
    · obtain ⟨hq,hd,_⟩ := h.prime q hm
      exact Nat.mem_primeFactors.mpr ⟨hq,hd,h.pos.ne'⟩
  constructor
  · rw [← prod_insert (f := fun q : ℕ => q) hn]
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) sub) (Nat.prod_primeFactors_dvd n)
  · apply Nat.mul_le_mul hgt.le
    simpa using (prod_le_prod (s := s.single) (f := fun _ => Q) (g := fun q => q)
      (fun _ _ => Nat.zero_le _) (fun q hq => (h.prime q hq).2.2.1))

theorem limits_of_prime (h : Valid B Q R n s) (hq : 0 < Q) (hqb : Q ≤ B)
    (hp : p ∈ large B n) :
    s.single.card ≤ 4 ∧ (s.single.card = 4 → s.other.card = 0) := by
  obtain ⟨hprod,hsize⟩ := distinct_product h hp
  constructor
  · by_contra! hbig
    have hpow := Nat.pow_le_pow_right hq (show 5 ≤ s.single.card by omega)
    exact (not_le_of_gt h.size) ((Nat.mul_le_mul_left B hpow).trans
      (hsize.trans (Nat.le_of_dvd h.pos hprod)))
  · intro he
    by_contra hn
    obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hd,hr,hpr⟩ := h.extra d hd
    obtain ⟨hp,hpb⟩ := mem_filter.mp hp
    have hpp := (Nat.mem_primeFactors.mp hp).1
    have hc : p.Coprime d := hpp.coprime_iff_not_dvd.mpr fun hpd =>
      (not_lt_of_ge (hqb.trans hpb.le)) (hpr p hpp hpd)
    have ht : (∏ q ∈ s.single, q).Coprime d := by
      apply Nat.Coprime.prod_left
      intro q hm
      obtain ⟨hqm,_,hl,_⟩ := h.prime q hm
      exact hqm.coprime_iff_not_dvd.mpr fun hqd => (not_lt_of_ge hl) (hpr q hqm hqd)
    have hdiv := (Nat.coprime_mul_iff_left.mpr ⟨hc,ht⟩).mul_dvd_of_dvd_of_dvd hprod hd
    rw [he] at hsize
    exact (not_le_of_gt h.joint) ((Nat.mul_le_mul hsize hr).trans (Nat.le_of_dvd h.pos hdiv))

end PairSieve
